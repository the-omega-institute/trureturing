/- GID: D5/S3/Weil/Mertens/PsiPowerExcursions
   generality: I
   mirror-B: D5/B/S3/Weil/Mertens/PsiPowerExcursions
   mirror-E: none(waiver:general-asymptotic-analysis)
   anchors: []
   utility: none
   digest: Derive both signed Chebyshev power excursions from an off-line zeta zero. -/
import D5.S3.Weil.Mertens.ActualPsiTailEulerBridge
import D5.S3.Weil.Mertens.CriticalThetaTailPeak
import D5.S3.Analytic.Boundary.WeightedLogDerivativeResidue
import D5.S3.Zeros.GRH.Lib.Analytic.Landau.PolarLandau

/-! Two-sided power excursions of the Chebyshev error forced by an off-line zero. -/

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace PsiPowerExcursions

open D5.S3.Weil.Mertens.PsiLaplaceContinuation
open D5.S3.Weil.Mertens.CriticalThetaTailPeak
open D5.S3.Analytic.Boundary.WeightedLogDerivativeResidue

private def poleCount (s : ℂ) : ℕ :=
  analyticOrderNatAt riemannZeta₁ s

private def transform (a : ℝ) (s : ℂ) : ℂ :=
  (a : ℂ) * (-(1 + logDeriv riemannZeta₁ s) / s)

private def residue (a : ℝ) (s : ℂ) : ℂ :=
  (a : ℂ) * (-(poleCount s : ℂ) / s)

private theorem normalizedOrder (s : ℂ) :
    meromorphicOrderAt riemannZeta₁ s = ((poleCount s : ℤ) : WithTop ℤ) := by
  have hana := differentiable_riemannZeta₁.analyticAt s
  have hfin : analyticOrderAt riemannZeta₁ s ≠ ⊤ := by
    intro h
    have hzero := (analyticOrderAt_eq_top.mp h)
    have han : AnalyticOnNhd ℂ riemannZeta₁ (Set.univ : Set ℂ) :=
      fun z _ => differentiable_riemannZeta₁.analyticAt z
    have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ s) hzero
    have hone := heq (mem_univ (1 : ℂ))
    simp [riemannZeta₁_one] at hone
  rw [hana.meromorphicOrderAt_eq]
  unfold poleCount analyticOrderNatAt
  cases h : analyticOrderAt riemannZeta₁ s with
  | top => exact (hfin h).elim
  | coe n => simp

private theorem logDeriv_limit (s : ℂ) :
    Tendsto (fun z : ℂ => (z - s) * logDeriv riemannZeta₁ z)
      (𝓝[≠] s) (𝓝 (poleCount s : ℂ)) := by
  obtain ⟨⟨h, hh, hp⟩, _, _⟩ := weighted_log_deriv_residue
    ({()} : Finset Unit) (fun _ => riemannZeta₁) (fun _ => 1)
    (fun _ => (poleCount s : ℤ)) s
    (fun _ _ => (differentiable_riemannZeta₁.analyticAt s).meromorphicAt)
    (fun _ _ => normalizedOrder s)
  simp only [Finset.sum_singleton, one_mul, Int.cast_natCast] at hp
  have hz : Tendsto (fun z : ℂ => z - s) (𝓝[≠] s) (𝓝 0) := by
    have hid : Tendsto (fun z : ℂ => z) (𝓝[≠] s) (𝓝 s) := nhdsWithin_le_nhds
    simpa only [sub_self] using hid.sub_const s
  have hr := hz.mul (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hl := (tendsto_const_nhds (x := (poleCount s : ℂ))).add hr
  simp only [zero_mul, add_zero] at hl
  apply hl.congr'
  filter_upwards [hp, self_mem_nhdsWithin] with z h₁ h₂
  have hzne : z - s ≠ 0 := sub_ne_zero.mpr (by simpa using h₂)
  rw [h₁]
  field_simp

private theorem residue_limit (a : ℝ) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun z : ℂ => (z - s) * transform a z) (𝓝[≠] s) (𝓝 (residue a s)) := by
  have hs0 := Complex.ne_zero_of_re_pos hs
  have hid : Tendsto (fun z : ℂ => z) (𝓝[≠] s) (𝓝 s) := nhdsWithin_le_nhds
  have hz := hid.sub_const s
  have hn := ((hz.add (logDeriv_limit s)).neg.div hid hs0).const_mul (a : ℂ)
  simp only [sub_self, zero_add] at hn
  unfold residue
  apply hn.congr
  intro z
  change (a : ℂ) * (-(z - s + (z - s) * logDeriv riemannZeta₁ z) / z) =
    (z - s) * ((a : ℂ) * (-(1 + logDeriv riemannZeta₁ z) / z))
  ring

private theorem polar_psi (a : ℝ) : IsPolar (fun t => a * qpsi t) (residue a) := by
  have hlog (s : ℂ) : MeromorphicAt (logDeriv riemannZeta₁) s :=
    (differentiable_riemannZeta₁.analyticAt s).meromorphicAt.logDeriv
  have hmer : Meromorphic (transform a) := by
    intro s
    unfold transform
    exact (MeromorphicAt.const _ _).mul
      (((MeromorphicAt.const _ _).add (hlog s)).neg.div (by fun_prop))
  refine ⟨measurable_const.mul qpsi_measurable, |a| * (Real.log 4 + 4 + 1),
    transform a, hmer, ?_, ?_, ?_, fun s hs => residue_limit a hs⟩
  · intro t ht
    have he := (Real.exp_pos t).le
    have hψ := Chebyshev.psi_le_const_mul_self he
    have hψ0 := Chebyshev.psi_nonneg (Real.exp t)
    have hqe : |qpsi t| ≤ Real.log 4 + 4 + 1 := by
      rw [qpsi, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ Real.exp (-t) * (Chebyshev.psi (Real.exp t) + Real.exp t) := by
          gcongr
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg hψ0, abs_of_nonneg he])
        _ ≤ Real.exp (-t) * ((Real.log 4 + 4) * Real.exp t + Real.exp t) := by
          gcongr
        _ = Real.log 4 + 4 + 1 := by
          rw [← add_one_mul, mul_left_comm, ← Real.exp_add]
          simp
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hqe (abs_nonneg a)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp ht))
  · intro s hs
    have hsub : 0 < (s - 1).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have he := Qpsi_eq_Mpsi 0 hsub
    unfold Qpsi Mpsi Apsi at he
    rw [intervalIntegral.integral_same, sub_zero, show 1 + (s - 1) = s by ring] at he
    unfold transform
    rw [← he, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    push_cast
    rw [show -(s - 1) = 1 - s by ring]
    ring
  · intro s hs
    have hs' : 1 ≤ s.re := hs
    have hne : riemannZeta₁ s ≠ 0 := by
      by_cases h1 : s = 1
      · simp [h1, riemannZeta₁_one]
      · intro h
        apply riemannZeta_ne_zero_of_one_le_re hs'
        rw [riemannZeta_eq_inv_sub_mul h1, h, mul_zero]
    have hz := differentiable_riemannZeta₁.analyticAt s
    have hd := hz.deriv.div hz hne
    unfold transform
    have ha : AnalyticAt ℂ (fun z : ℂ => (a : ℂ)) s := analyticAt_const
    exact (analyticAt_id.sub analyticAt_const).mul
      (ha.mul ((analyticAt_const.add hd).neg.div analyticAt_id
        (Complex.ne_zero_of_re_pos (zero_lt_one.trans_le hs'))))

private theorem residue_real (a : ℝ) {x : ℝ} (hx : 0 < x) : residue a x = 0 := by
  have hn := normalized_zeta_real_ne_zero hx
  have h0 := (differentiable_riemannZeta₁.analyticAt (x : ℂ)).analyticOrderAt_eq_zero.mpr hn
  simp [residue, poleCount, analyticOrderNatAt, h0]

private theorem residue_ne_zero {a : ℝ} (ha : a ≠ 0) {ρ : ℂ}
    (hρ0 : 0 < ρ.re) (hρ1 : ρ ≠ 1) (hρ : riemannZeta ρ = 0) : residue a ρ ≠ 0 := by
  have hz : riemannZeta₁ ρ = 0 := by
    have he := riemannZeta_eq_inv_sub_mul hρ1
    rw [hρ] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hρ1))
  have hord := (differentiable_riemannZeta₁.analyticAt ρ).analyticOrderAt_ne_zero.mpr hz
  have hfinite := normalizedOrder ρ
  have hp : poleCount ρ ≠ 0 := by
    intro hp
    rw [hp] at hfinite
    have hana := differentiable_riemannZeta₁.analyticAt ρ
    rw [hana.meromorphicOrderAt_eq] at hfinite
    cases hh : analyticOrderAt riemannZeta₁ ρ with
    | top => simp [hh] at hfinite
    | coe n =>
        simp [hh] at hfinite
        exact hord (by simpa [hfinite] using hh)
  unfold residue
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ha)
    (div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp))
      (Complex.ne_zero_of_re_pos hρ0))

private theorem exists_log_excursion {a σ : ℝ} (ha : a ≠ 0) (hσ : 0 < σ)
    {ρ : ℂ} (hσρ : σ < ρ.re) (hρ1 : ρ ≠ 1) (hρ : riemannZeta ρ = 0)
    (T : ℝ) : ∃ t > T, Real.exp ((σ - 1) * t) < a * qpsi t := by
  by_contra! h
  have hev : ∀ᶠ t : ℝ in atTop, a * qpsi t ≤ Real.exp ((σ - 1) * t) :=
    (eventually_gt_atTop T).mono h
  have hr : ∀ x : ℝ, σ < x → 0 ≤ (residue a x).re := by
    intro x hx
    simp [residue_real a (hσ.trans hx)]
  exact residue_ne_zero ha (hσ.trans hσρ) hρ1 hρ
    ((polar_psi a).landau hσ hr hev hσρ)

/-- Every nonzero off-axis residue above σ forces arbitrarily late excursions of the
literal Chebyshev ψ error in both signs at scale x^σ. -/
theorem psi_two_sided_power_excursions_of_off_line_zero {σ : ℝ} {ρ : ℂ}
    (hσ : 0 < σ) (hσρ : σ < ρ.re) (hρlt : ρ.re < 1)
    (hρ : riemannZeta ρ = 0) (M : ℝ) (hM : 0 < M) (X : ℝ) :
    (∃ u > X, M * u ^ σ < Chebyshev.psi u - u) ∧
      (∃ v > X, M * v ^ σ < v - Chebyshev.psi v) := by
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    norm_num at hρlt
  have hp (a : ℝ) (ha : a ≠ 0) :
      ∃ u > X, u ^ σ < a * (Chebyshev.psi u - u) := by
    obtain ⟨t, ht, hmain⟩ := exists_log_excursion ha hσ hσρ hρ1 hρ
      (Real.log (max X 1))
    refine ⟨Real.exp t, ?_, ?_⟩
    · have hX : 0 < max X 1 := zero_lt_one.trans_le (le_max_right X 1)
      exact (le_max_left X 1).trans_lt (by
        simpa [Real.exp_log hX] using Real.exp_lt_exp.mpr ht)
    · have hmul := mul_lt_mul_of_pos_right hmain (Real.exp_pos t)
      unfold qpsi at hmul
      rw [← Real.exp_add, show (σ - 1) * t + t = t * σ by ring] at hmul
      rw [← Real.exp_mul]
      have he : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc
        _ < a * (Real.exp (-t) * (Chebyshev.psi (Real.exp t) - Real.exp t)) *
            Real.exp t := hmul
        _ = a * (Chebyshev.psi (Real.exp t) - Real.exp t) := by
          linear_combination a * (Chebyshev.psi (Real.exp t) - Real.exp t) * he
  obtain ⟨u, hu, hpu⟩ := hp M⁻¹ (inv_ne_zero hM.ne')
  obtain ⟨v, hv, hpv⟩ := hp (-M⁻¹) (neg_ne_zero.mpr (inv_ne_zero hM.ne'))
  refine ⟨⟨u, hu, ?_⟩, ⟨v, hv, ?_⟩⟩
  · have hu' : u ^ σ < (Chebyshev.psi u - u) / M := by
      simpa only [div_eq_mul_inv, mul_comm] using hpu
    simpa only [mul_comm M] using (lt_div_iff₀ hM).mp hu'
  · have hv' : v ^ σ < (v - Chebyshev.psi v) / M := by
      calc
        v ^ σ < -M⁻¹ * (Chebyshev.psi v - v) := hpv
        _ = (v - Chebyshev.psi v) / M := by ring
    simpa only [mul_comm M] using (lt_div_iff₀ hM).mp hv'


end PsiPowerExcursions
