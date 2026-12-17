/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Taylor/ContactRemainder
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Contact-curve and divided-gap coefficients from a cubic Taylor remainder. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.TruncatedTaylor

open Filter Asymptotics
open scoped Topology ContDiff Nat Interval
open Finsupp MvPowerSeries
theorem linear_size_of_nonzero_derivative {d : ℝ → ℝ} {c : ℝ}
    (h : HasDerivAt d c 0) (h₀ : d 0 = 0) (hc : c ≠ 0) :
    (fun t : ℝ => t) =O[𝓝 0] d := by
  have hcPos : 0 < ‖c‖ := norm_pos_iff.2 hc
  refine isBigO_iff.2 ⟨2/‖c‖,?_⟩
  filter_upwards [h.isLittleO.def (half_pos hcPos)] with t ht
  have ht' : ‖d t-c*t‖ ≤ (‖c‖/2)*‖t‖ := by
    simpa [h₀, smul_eq_mul, mul_comm t c] using ht
  have hTriangle : ‖c*t‖ ≤ ‖d t‖+‖d t-c*t‖ := calc
    ‖c*t‖ = ‖d t-(d t-c*t)‖ := congrArg (fun y : ℝ => ‖y‖) (by ring)
    _ ≤ _ := norm_sub_le _ _
  rw [norm_mul] at hTriangle
  have hBound : ‖c‖*‖t‖/2 ≤ ‖d t‖ := by linarith only [hTriangle,ht']
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hcPos).2
  linarith only [hBound]

theorem drop_linear_factor {r d : ℝ → ℝ} {n : ℕ}
    (hr : r 0 = 0) (hd : (fun t : ℝ => t) =O[𝓝 0] d)
    (h : (fun t => d t*r t) =o[𝓝 0] (fun t => t^(n+1))) :
    r =o[𝓝 0] (fun t => t^n) := by
  obtain ⟨C,hC,hC'⟩ := hd.exists_pos
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [hC'.bound, h.def (div_pos hε hC)] with t ht hError
  by_cases hdt : d t = 0
  · have ht0 : t = 0 := by
      apply norm_eq_zero.mp
      exact le_antisymm (by simpa [hdt] using ht) (norm_nonneg _)
    rw [ht0,hr,norm_zero]
    positivity
  · have hdt' : 0 < ‖d t‖ := norm_pos_iff.2 hdt
    rw [norm_mul, pow_succ, norm_mul] at hError
    have hBound := (mul_le_mul_of_nonneg_left ht
      (mul_nonneg (div_nonneg hε.le hC.le) (norm_nonneg (t^n)))).trans_eq
      (show (ε/C)*‖t^n‖*(C*‖d t‖) = ‖d t‖*(ε*‖t^n‖) by
        field_simp)
    exact le_of_mul_le_mul_left (hError.trans (by simpa only [mul_assoc] using hBound)) hdt'

theorem compose_remainder_at_linear_scale {G P : ℝ × ℝ → ℝ}
    {g : ℝ → ℝ} {g' : ℝ} {n : ℕ}
    (hG : (fun x => G x-P x) =o[𝓝 0] (fun x => ‖x‖^n))
    (hg : HasDerivAt g g' 0) (hg₀ : g 0 = 0) :
    (fun t => G (t,g t)-P (t,g t)) =o[𝓝 0] (fun t => t^n) := by
  have hNear : Tendsto (fun t : ℝ => (t,g t)) (𝓝 0) (𝓝 (0 : ℝ × ℝ)) := by
    exact tendsto_id.prodMk_nhds (by simpa [hg₀] using hg.continuousAt.tendsto)
  have hgO : g =O[𝓝 0] (fun t : ℝ => t) := by simpa [hg₀] using hg.isBigO_sub
  have hScale : (fun t : ℝ => (t,g t)) =O[𝓝 0] (fun t => t) :=
    (isBigO_refl _ _).prod_left hgO
  have hPow : (fun t : ℝ => ‖(t,g t)‖^n) =O[𝓝 0] (fun t => t^n) := by
    simpa only [← norm_pow, isBigO_norm_right] using hScale.norm_norm.pow n
  exact (hG.comp_tendsto hNear).trans_isBigO hPow

theorem contact_quotient_quadratic_remainder
    {G : ℝ × ℝ → ℝ} {W τ : ℝ → ℝ} {s slope a10 a20 a11 a30 a21 a12 : ℝ}
    (hW : HasDerivAt W s 0) (hW₀ : W 0 = 0) (hslope : slope ≠ s) (hτ₀ : τ 0 = 1)
    (hContact : ∀ᶠ t in 𝓝 0, G (t,W t) = 0)
    (hRatio : ∀ᶠ t in 𝓝 0, slope*t-W t ≠ 0 → G (t,slope*t) = (slope*t-W t)*τ t)
    (hG : (fun x : ℝ × ℝ =>
      G x-(a10*x.1+x.2+a20*x.1^2+a11*x.1*x.2+a30*x.1^3+
        a21*x.1^2*x.2+a12*x.1*x.2^2)) =o[𝓝 0] (fun x => ‖x‖^3)) :
    (fun t : ℝ => τ t-(1+a11*t+(a21+(slope+s)*a12)*t^2)) =o[𝓝 0] (fun t => t^2) := by
  let P (x : ℝ × ℝ) := a10*x.1+x.2+a20*x.1^2+a11*x.1*x.2+a30*x.1^3+
      a21*x.1^2*x.2+a12*x.1*x.2^2
  let d (t : ℝ) := slope*t-W t
  let Q (t : ℝ) := 1+a11*t+a21*t^2+a12*t*(slope*t+W t)
  have hLine : HasDerivAt (fun t : ℝ => slope*t) slope 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul slope
  have hd : HasDerivAt d (slope-s) 0 := hLine.sub hW
  have hd₀ : d 0 = 0 := by simp [d,hW₀]
  have hLower := linear_size_of_nonzero_derivative hd hd₀ (sub_ne_zero.mpr hslope)
  obtain ⟨C,hC,hC'⟩ := hLower.exists_pos
  have h₁ := compose_remainder_at_linear_scale (P := P) hG hLine (by simp)
  have h₂ := compose_remainder_at_linear_scale (P := P) hG hW hW₀
  have hR : (fun t => d t*(τ t-Q t)) =o[𝓝 0] (fun t => t^3) := by
    refine (h₁.sub h₂).congr' ?_ .rfl
    filter_upwards [hContact,hRatio,hC'.bound] with t hContact' hRatio' hLower'
    have hP : P (t,slope*t)-P (t,W t) = d t*Q t := by unfold P d Q; ring
    by_cases ht : d t = 0
    · have hsame : slope*t = W t := sub_eq_zero.mp ht
      change (G (t,slope*t)-P (t,slope*t))-(G (t,W t)-P (t,W t)) = d t*(τ t-Q t)
      simp [hsame,ht]
    · change (G (t,slope*t)-P (t,slope*t))-(G (t,W t)-P (t,W t)) = d t*(τ t-Q t)
      rw [hRatio' ht,hContact']
      linarith only [hP, mul_sub (d t) (τ t) (Q t)]
  have hCore : (fun t => τ t-Q t) =o[𝓝 0] (fun t => t^2) :=
    drop_linear_factor (r := fun t => τ t-Q t) (by simp [Q,hτ₀]) hLower hR
  have hWError : (fun t => W t-s*t) =o[𝓝 0] (fun t => t) := by
    simpa [hW₀, smul_eq_mul, mul_comm s] using hW.isLittleO
  have hSecond : (fun t => a12*t*(W t-s*t)) =o[𝓝 0] (fun t => t^2) := by
    simpa [pow_two, mul_assoc] using ((isBigO_refl (fun t : ℝ => t) (𝓝 0)).mul_isLittleO hWError).const_mul_left a12
  refine (hCore.add hSecond).congr_left fun t => ?_
  unfold Q
  ring


theorem contact_curve_quadratic_remainder
    {G : ℝ × ℝ → ℝ} {W : ℝ → ℝ} {s a10 a20 a11 a30 a21 a12 : ℝ}
    (hW : HasDerivAt W s 0) (hW₀ : W 0 = 0)
    (hContact : ∀ᶠ t in 𝓝 0, G (t,W t) = 0)
    (hG : (fun x : ℝ × ℝ =>
      G x-(a10*x.1+x.2+a20*x.1^2+a11*x.1*x.2+a30*x.1^3+
        a21*x.1^2*x.2+a12*x.1*x.2^2)) =o[𝓝 0] (fun x => ‖x‖^3)) :
    a10 = -s ∧
      (fun t : ℝ => W t-(s*t-(a20+s*a11)*t^2)) =o[𝓝 0] (fun t => t^2) := by
  let P (x : ℝ × ℝ) := a10*x.1+x.2+a20*x.1^2+a11*x.1*x.2+a30*x.1^3+
      a21*x.1^2*x.2+a12*x.1*x.2^2
  have hp := compose_remainder_at_linear_scale (P := P) hG hW hW₀
  have hP : (fun t => P (t,W t)) =o[𝓝 0] (fun t : ℝ => t^3) := by
    refine hp.neg_left.congr' (hContact.mono fun t ht => ?_) .rfl
    simp only [ht, zero_sub, neg_neg]
  have hWError : (fun t => W t-s*t) =o[𝓝 0] (fun t => t) := by
    simpa [hW₀, smul_eq_mul, mul_comm s] using hW.isLittleO
  have hWO : W =O[𝓝 0] (fun t : ℝ => t) := by simpa [hW₀] using hW.isBigO_sub
  have hBig : (fun t : ℝ => t) =O[𝓝 0] (fun t => t) := isBigO_refl _ _
  have h₂ : (fun t => P (t,W t)) =o[𝓝 0] (fun t : ℝ => t^2) :=
    hP.isBigO.trans_isLittleO (isLittleO_pow_pow (by decide : 2 < 3))
  have hMixed₁ : (fun t => a11*t*(W t-s*t)) =o[𝓝 0] (fun t => t^2) := by
    simpa [pow_two,mul_assoc] using (hBig.mul_isLittleO hWError).const_mul_left a11
  have hMixed₂ : (fun t => a21*t^2*W t) =o[𝓝 0] (fun t => t^2) := by
    have h := ((hBig.pow 2).mul hWO).const_mul_left a21
    simp only [mul_assoc] at h ⊢
    exact h.trans_isLittleO (by simpa only [pow_succ _ 2] using
      (isLittleO_pow_pow (𝕜 := ℝ) (by decide : 2 < 3)))
  have hMixed₃ : (fun t => a12*t*(W t)^2) =o[𝓝 0] (fun t => t^2) := by
    have h : (fun t => a12*t*(W t)^2) =O[𝓝 0] (fun t => t^3) := by
      have h := (hBig.mul (hWO.pow 2)).const_mul_left a12
      exact (h.congr_left (fun t => by ring)).congr_right (fun t => by ring)
    exact h.trans_isLittleO (isLittleO_pow_pow (by decide : 2 < 3))
  have hPure : (fun t : ℝ => a30*t^3) =o[𝓝 0] (fun t => t^2) :=
    (isLittleO_pow_pow (by decide : 2 < 3)).const_mul_left a30
  have hResult : (fun t => W t + a10*t + (a20+s*a11)*t^2) =o[𝓝 0] (fun t => t^2) := by
    refine ((((h₂.sub hMixed₁).sub hMixed₂).sub hMixed₃).sub hPure).congr_left fun t => ?_
    unfold P
    ring
  have hLinear : (fun t => W t-(-a10)*t) =o[𝓝 0] (fun t => t) := by
    have hSmall := hResult.isBigO.trans_isLittleO (isLittleO_pow_id (by decide : 1 < 2))
    have hQ : (fun t : ℝ => (a20+s*a11)*t^2) =o[𝓝 0] (fun t => t) :=
      (isLittleO_pow_id (by decide : 1 < 2)).const_mul_left _
    exact (hSmall.sub hQ).congr_left fun t => by ring
  have hDeriv : HasDerivAt W (-a10) 0 := HasDerivAt.of_isLittleO (by
    simpa [hW₀,smul_eq_mul,mul_comm] using hLinear)
  have he := hW.unique hDeriv
  have he' : a10 = -s := by linarith
  exact ⟨he',hResult.congr_left (by intro t; rw [he']; ring)⟩

noncomputable def exponent (i j : ℕ) : Fin 2 →₀ ℕ := single 0 i + single 1 j

private theorem exponent_apply_zero (i j : ℕ) : exponent i j 0 = i := by
  simp [exponent]
private theorem exponent_apply_one (i j : ℕ) : exponent i j 1 = j := by
  simp [exponent, show (1 : Fin 2) ≠ 0 by decide]
private theorem degree_exponent (i j : ℕ) : (exponent i j).degree = i + j := by
  simp [exponent, Finsupp.degree_single]
private theorem exponent_inj {i j u v : ℕ} : exponent i j = exponent u v ↔ i = u ∧ j = v := by
  constructor
  · intro h
    exact ⟨by simpa [exponent_apply_zero] using congrArg (fun m : Fin 2 →₀ ℕ => m 0) h,
      by simpa [exponent_apply_one] using congrArg (fun m : Fin 2 →₀ ℕ => m 1) h⟩
  · rintro ⟨rfl,rfl⟩; rfl

noncomputable def cubicPolynomial (a : ℕ → ℕ → ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.monomial (exponent 0 0) (a 0 0) +
  MvPolynomial.monomial (exponent 1 0) (a 1 0) +
  MvPolynomial.monomial (exponent 0 1) (a 0 1) +
  MvPolynomial.monomial (exponent 2 0) (a 2 0) +
  MvPolynomial.monomial (exponent 1 1) (a 1 1) +
  MvPolynomial.monomial (exponent 0 2) (a 0 2) +
  MvPolynomial.monomial (exponent 3 0) (a 3 0) +
  MvPolynomial.monomial (exponent 2 1) (a 2 1) +
  MvPolynomial.monomial (exponent 1 2) (a 1 2) +
  MvPolynomial.monomial (exponent 0 3) (a 0 3)

theorem truncTotal_four_eq_cubic (p : MvPowerSeries (Fin 2) ℝ) :
    p.truncTotal 4 = cubicPolynomial (fun i j => p.coeff (exponent i j)) := by
  ext m
  have hm : exponent (m 0) (m 1) = m := by
    ext i
    fin_cases i
    · exact exponent_apply_zero ..
    · exact exponent_apply_one ..
  let x := m 0
  let y := m 1
  change exponent x y = m at hm
  rw [← hm, MvPowerSeries.coeff_truncTotal_eq_ite, degree_exponent]
  by_cases h : x+y < 4
  · have hx : x < 4 := by omega
    have hy : y < 4 := by omega
    interval_cases x <;> interval_cases y <;>
      first | (exfalso; omega) | norm_num [cubicPolynomial, MvPolynomial.coeff_monomial, exponent_inj]
  · have hd {i j : ℕ} (hs : i+j < 4) : ¬ (i=x ∧ j=y) := by
      rintro ⟨rfl,rfl⟩
      exact h hs
    simp [cubicPolynomial, MvPolynomial.coeff_monomial, exponent_inj, h, hd (by decide : 0+0<4),
      hd (by decide : 1+0<4), hd (by decide : 0+1<4), hd (by decide : 2+0<4),
      hd (by decide : 1+1<4), hd (by decide : 0+2<4), hd (by decide : 3+0<4),
      hd (by decide : 2+1<4), hd (by decide : 1+2<4), hd (by decide : 0+3<4)]

private theorem eval_exponent_monomial (x : Fin 2 → ℝ) (i j : ℕ) (a : ℝ) :
    (MvPolynomial.monomial (exponent i j) a).eval x = a*x 0^i*x 1^j := by
  rw [MvPolynomial.eval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  rw [exponent_apply_zero,exponent_apply_one,mul_assoc]

theorem cubicPolynomial_eval (a : ℕ → ℕ → ℝ) (x : Fin 2 → ℝ) :
    (cubicPolynomial a).eval x =
      a 0 0 + a 1 0*x 0 + a 0 1*x 1 + a 2 0*x 0^2 + a 1 1*x 0*x 1 + a 0 2*x 1^2 +
        a 3 0*x 0^3 + a 2 1*x 0^2*x 1 + a 1 2*x 0*x 1^2 + a 0 3*x 1^3 := by
  simp [cubicPolynomial,eval_exponent_monomial]
