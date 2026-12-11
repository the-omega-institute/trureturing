/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapAnchorRadial
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapAnchorRadial
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.Polynomial]
   utility: none
   digest: The diagonal anchor curvature changes its minimizing depth at a unique fixed cap. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The pure-anchor curvature along the colliding depths at a fixed cap. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set Topology Polynomial
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial

open private anchorDomain anchorHessian_continuousAt from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit

private theorem second_quotient {N D : ℝ → ℝ} {x : ℝ}
    (hN : ContDiffAt ℝ 2 N x) (hD : ContDiffAt ℝ 2 D x) (hDx : D x ≠ 0) :
    iteratedDeriv 2 (fun t => N t / D t) x =
      ((iteratedDeriv 2 N x * D x - N x * iteratedDeriv 2 D x) * D x -
        2 * (deriv N x * D x - N x * deriv D x) * deriv D x) / D x^3 := by
  have hQ := hN.div hD hDx
  have hNear := hD.continuousAt.eventually_ne hDx
  have hEq : (fun t => N t / D t * D t) =ᶠ[𝓝 x] N :=
    hNear.mono fun t ht => div_mul_cancel₀ _ ht
  have hProd := hEq.iteratedDeriv_eq 2
  change iteratedDeriv 2 (fun t => (N / D) t * D t) x = _ at hProd
  rw [iteratedDeriv_fun_mul hQ hD] at hProd
  norm_num [Finset.sum_range_succ, iteratedDeriv_one] at hProd
  have hN' := (hN.differentiableAt (by norm_num : (2:WithTop ℕ∞) ≠ 0)).hasDerivAt
  have hD' := (hD.differentiableAt (by norm_num : (2:WithTop ℕ∞) ≠ 0)).hasDerivAt
  have hQ' : deriv (N / D) x = _ := (hN'.div hD' hDx).deriv
  rw [hQ'] at hProd
  apply (eq_div_iff (pow_ne_zero 3 hDx)).mpr
  field_simp [hDx] at hProd
  linear_combination hProd

private def meanGapCost (c m g : ℝ) : ℝ :=
  (m*(8-6*c*m+4*(c*m)^2)+2*c*(2*c*m-1)*g^2) / (4*(1-c*m)*(m^2-g^2)^2)

private theorem meanGapCost_eq {c m g : ℝ}
    (hu : m-g ≠ 0) (hv : m+g ≠ 0) (hc : 1-c*m ≠ 0) :
    normalizeCost 1 0 0 c (m-g,m+g) = meanGapCost c m g := by
  have hsum : 2-c*(m-g)-c*(m+g)=2*(1-c*m) := by ring
  have hprod : m^2-g^2=(m-g)*(m+g) := by ring
  unfold meanGapCost
  simp only [normalizeCost, one_mul, zero_mul, add_zero]
  rw [hsum,hprod]
  field_simp [hu,hv,hc]
  ring

private theorem meanGapCost_scaled {c m M G : ℝ} (hm : m ≠ 0) :
    meanGapCost c (m*M) (m*G) = m⁻¹^3 * meanGapCost (c*m) M G := by
  unfold meanGapCost
  have h₁ : m*M*(8-6*c*(m*M)+4*(c*(m*M))^2)+2*c*(2*c*(m*M)-1)*(m*G)^2 =
      m * (M*(8-6*(c*m)*M+4*((c*m)*M)^2)+2*(c*m)*(2*(c*m)*M-1)*G^2) := by ring
  have h₂ : 4*(1-c*(m*M))*((m*M)^2-(m*G)^2)^2 =
      m^4*(4*(1-(c*m)*M)*(M^2-G^2)^2) := by ring
  rw [h₁,h₂,mul_div_mul_comm]
  rw [show m/m^4 = m⁻¹^3 by field_simp [hm]]

private theorem eval_second (p : ℝ[X]) (x : ℝ) :
    iteratedDeriv 2 (fun t => p.eval t) x = p.derivative.derivative.eval x := by
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  have h : deriv (fun t => p.eval t) = fun t => p.derivative.eval t := funext fun _ => p.deriv
  rw [h, Polynomial.deriv]

private def meanEntry (c g : ℝ) : ℝ :=
  g^6*c^3 + 6*g^4*c^4 - 22*g^4*c^3 + 18*g^4*c^2 - g^4*c
    + 36*g^2*c^4 - 99*g^2*c^3 + 108*g^2*c^2 - 74*g^2*c + 24*g^2
    + 6*c^4 - 24*c^3 + 66*c^2 - 69*c + 24

private def mixedEntry (c g : ℝ) : ℝ :=
  (1-c) * (-g^5*c^2 + 24*g^3*c^3 - 42*g^3*c^2 + 20*g^3*c - 8*g^3
    + 24*g*c^3 - 53*g*c^2 + 76*g*c - 40*g)

private def gapEntry (c g : ℝ) : ℝ :=
  (1-c)^2 * (6*g^4*c^2 - 3*g^4*c + 36*g^2*c^2 - 38*g^2*c + 40*g^2
    + 6*c^2 - 7*c + 8)

private def hessianQuadraticNumerator (c g a b : ℝ) : ℝ :=
  a^2 * meanEntry c g + 2*a*b * mixedEntry c g + b^2 * gapEntry c g

private theorem unitMeanSecond (c g a b : ℝ) (hc : c ≠ 1) (hg : g^2 ≠ 1) :
    iteratedDeriv 2 (fun r => meanGapCost c (1+r*a) (g+r*b)) 0 =
      hessianQuadraticNumerator c g a b / ((1-c)^3*(1-g^2)^4) := by
  let M : ℝ[X] := 1 + C a * X
  let G : ℝ[X] := C g + C b * X
  let P : ℝ[X] := C c * M
  let N : ℝ[X] := M*(8-6*P+4*P^2)+2*C c*(2*P-1)*G^2
  let D : ℝ[X] := 4*(1-P)*(M^2-G^2)^2
  have hEq : (fun r => meanGapCost c (1+r*a) (g+r*b)) = fun r => N.eval r / D.eval r := by
    funext r
    simp [meanGapCost, N, D, P, M, G]
    ring
  rw [hEq]
  have hN : ContDiffAt ℝ 2 (fun t => N.eval t) 0 := by
    dsimp [N,D,P,M,G]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat, eval_one, eval_C, eval_X]
    fun_prop
  have hD : ContDiffAt ℝ 2 (fun t => D.eval t) 0 := by
    dsimp [N,D,P,M,G]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat, eval_one, eval_C, eval_X]
    fun_prop
  have hdc : 1-c ≠ 0 := sub_ne_zero.mpr hc.symm
  have hdg : 1-g^2 ≠ 0 := sub_ne_zero.mpr hg.symm
  have hd : D.eval 0 ≠ 0 := by
    simpa [D, P, M, G] using mul_ne_zero (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) hdc)
      (pow_ne_zero 2 hdg)
  rw [second_quotient hN hD hd, eval_second, eval_second, Polynomial.deriv, Polynomial.deriv]
  simp [N, D, P, M, G, derivative_add, derivative_sub, derivative_mul, derivative_pow,
    hessianQuadraticNumerator, meanEntry, mixedEntry, gapEntry]
  field_simp [hdc, hdg]
  ring

private theorem normalized_anchor_hessian_formula (c m g a b : ℝ)
    (hm : 0 < m) (hmg : |g| < m) (hcm : c*m < 1) :
    lineHessian (normalizeCost 1 0 0 c) (m-g,m+g) (a-b,a+b) =
      hessianQuadraticNumerator (c*m) (g/m) a b / (m^5*(1-c*m)^3*(1-(g/m)^2)^4) := by
  let M := fun r : ℝ => m+r*a
  let G := fun r : ℝ => g+r*b
  have hU0 : M 0 - G 0 ≠ 0 := by
    simpa [M,G] using (sub_pos.mpr (lt_of_abs_lt hmg)).ne'
  have hV0 : M 0 + G 0 ≠ 0 := by
    have h := neg_lt_of_abs_lt hmg
    have hReal : 0 < m+g := by linarith
    simpa [M,G] using hReal.ne'
  have hC0 : 1-c*(M 0) ≠ 0 := by simpa [M] using (sub_pos.mpr hcm).ne'
  have hU : Continuous (fun r => M r - G r) := by dsimp [M,G]; fun_prop
  have hV : Continuous (fun r => M r + G r) := by dsimp [M,G]; fun_prop
  have hC : Continuous (fun r => 1-c*(M r)) := by dsimp [M]; fun_prop
  have hNear : (fun r : ℝ => normalizeCost 1 0 0 c (r • (a-b,a+b)+(m-g,m+g))) =ᶠ[𝓝 0]
      (fun r => meanGapCost c (M r) (G r)) := by
    filter_upwards [hU.continuousAt.eventually_ne hU0, hV.continuousAt.eventually_ne hV0,
      hC.continuousAt.eventually_ne hC0] with r hrU hrV hrC
    have hPath : r • (a-b,a+b)+(m-g,m+g) = (M r - G r, M r + G r) := by
      apply Prod.ext <;> simp [M, G, smul_eq_mul] <;> ring
    rw [hPath, meanGapCost_eq hrU hrV hrC]
  have hScaled : (fun r => meanGapCost c (M r) (G r)) =
      fun r => m⁻¹^3 * meanGapCost (c*m) (1+r*(a/m)) (g/m+r*(b/m)) := by
    funext r
    have heM : M r = m*(1+r*(a/m)) := by dsimp [M]; field_simp
    have heG : G r = m*(g/m+r*(b/m)) := by dsimp [G]; field_simp
    rw [heM, heG, meanGapCost_scaled hm.ne']
  have hg' : (g/m)^2 < 1 := by
    rw [← sq_abs (g/m), ← one_pow (n := 2)]
    apply (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mpr
    rw [abs_div, abs_of_pos hm, div_lt_one hm]
    exact hmg
  rw [lineHessian, hNear.iteratedDeriv_eq, hScaled, iteratedDeriv_const_mul_field,
    unitMeanSecond (c*m) (g/m) (a/m) (b/m) hcm.ne hg'.ne]
  unfold hessianQuadraticNumerator
  field_simp [hm.ne', (sub_pos.mpr hcm).ne', (sub_pos.mpr hg').ne']

private theorem normalized_diagonal_second {c m : ℝ} (hm : 0 < m) (hcm : c*m < 1) :
    lineHessian (normalizeCost 1 0 0 c) (m,m) (Real.sqrt 2/2,-(Real.sqrt 2/2)) =
      (8-7*c*m+6*(c*m)^2)/(2*(1-c*m)*m^5) := by
  let k : ℝ := Real.sqrt 2 / 2
  have hk : k^2 = 1/2 := by
    dsimp [k]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h := normalized_anchor_hessian_formula c m 0 0 (-k) hm (by simpa) hcm
  change lineHessian (normalizeCost 1 0 0 c) (m,m) (k,-k) = _
  norm_num [hessianQuadraticNumerator, gapEntry, neg_sq, hk] at h
  rw [h]
  field_simp [hm.ne', (sub_pos.mpr hcm).ne']
  ring

/-- The cubic determining the sign of the radial derivative. -/
def anchorRadialNumerator (c : ℝ) : ℝ := 40 - 76*c + 53*c^2 - 24*c^3

/-- The anti-diagonal Hessian at the extended repeated depth. -/
def diagonalCurvature (c m : ℝ) : ℝ :=
  (8-7*c*m+6*(c*m)^2)/(2*(1-c*m)*m^5)

private theorem nearby_off_diagonal {c m target : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hm₀ : 0 < m) (hm₁ : m < 1) (hle : diagonalCurvature c m < target) :
    ∃ z : ℝ × ℝ, 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1 ∧
      lineHessian (normalizeCost 1 0 0 c) z (Real.sqrt 2/2,-(Real.sqrt 2/2)) < target := by
  let d : ℝ × ℝ := (Real.sqrt 2/2,-(Real.sqrt 2/2))
  have hcm : c*m < 1 := (mul_lt_of_lt_one_right hc₀ hm₁).trans hc₁
  have hPoint : (c,(m,m)) ∈ anchorDomain := ⟨hm₀, hm₀, by linarith⟩
  have h := anchorHessian_continuousAt (α := 1) (d := d) hPoint
  let path := fun r : ℝ => (c, ((m-r,m+r), d))
  have hPath : ContinuousAt path (0:ℝ) := by dsimp [path]; fun_prop
  have h' := (show ContinuousAt _ (path 0) from by simpa [path] using h).comp hPath
  let F := fun r : ℝ => lineHessian (normalizeCost 1 0 0 c) (m-r,m+r) d
  have hF : ContinuousAt F 0 := h'
  have h0 : F 0 < target := by
    simpa [F, d, sub_zero, add_zero, normalized_diagonal_second hm₀ hcm, diagonalCurvature] using hle
  have hSmall := hF.eventually (Iio_mem_nhds h0)
  have hb : 0 < min m (1-m) := lt_min hm₀ (sub_pos.mpr hm₁)
  have hevent : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < r ∧ r < min m (1-m) ∧ F r < target := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds hb), nhdsWithin_le_nhds hSmall] with r hr hb hF
    exact ⟨hr,hb,hF⟩
  obtain ⟨r,hr,hb,hF⟩ := hevent.exists
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hb
  exact ⟨(m-r,m+r), by dsimp; linarith, by dsimp; linarith, by dsimp; linarith, hF⟩

private theorem anchorRadialNumerator_strictAnti : StrictAnti anchorRadialNumerator := by
  intro x y hxy
  have hpos : 0 < 76 - 53*(y+x) + 24*(y^2+y*x+x^2) := by
    nlinarith only [sq_nonneg (y+x-53/36), sq_nonneg (y-x)]
  have hp := mul_pos (sub_pos.mpr hxy) hpos
  dsimp [anchorRadialNumerator]
  nlinarith only [hp]

private theorem anchor_radial_root :
    ∃! c : ℝ, c ∈ Ioo (82224/100000:ℝ) (82225/100000) ∧ anchorRadialNumerator c = 0 := by
  let a : ℝ := 82224/100000
  let b : ℝ := 82225/100000
  have hab : a ≤ b := by norm_num [a,b]
  have ha : 0 < anchorRadialNumerator a := by norm_num [anchorRadialNumerator,a]
  have hb : anchorRadialNumerator b < 0 := by norm_num [anchorRadialNumerator,b]
  have hc : Continuous anchorRadialNumerator := by unfold anchorRadialNumerator; fun_prop
  obtain ⟨r,hr,heq⟩ := intermediate_value_Icc' hab hc.continuousOn ⟨hb.le, ha.le⟩
  have hr' : r ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩
    · rintro rfl
      exact ha.ne' heq
    · rintro rfl
      exact hb.ne heq
  exact ⟨r, ⟨hr',heq⟩, fun z hz => anchorRadialNumerator_strictAnti.injective (hz.2.trans heq.symm)⟩

private theorem diagonalCurvature_deriv {c m : ℝ} (hm : 0 < m) (hcm : c*m < 1) :
    HasDerivAt (diagonalCurvature c)
      (-anchorRadialNumerator (c*m)/(2*(1-c*m)^2*m^6)) m := by
  have hx := (hasDerivAt_id m).const_mul c
  have hTop := (((hasDerivAt_id m).const_mul (7*c)).const_sub 8).add
    ((hx.pow 2).const_mul 6)
  have hBottom := ((hx.const_sub 1).const_mul 2).mul ((hasDerivAt_id m).pow 5)
  have hne : 2*(1-c*m)*m^5 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (sub_pos.mpr hcm).ne') (pow_ne_zero _ hm.ne')
  convert hTop.div hBottom hne using 1
  · funext m
    simp only [diagonalCurvature, Pi.div_apply, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, id_eq]
  · simp only [anchorRadialNumerator, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, id_eq,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp [hm.ne', (sub_pos.mpr hcm).ne']
    ring

private theorem diagonalCurvature_unique_minimum {c r : ℝ} (hc : c ∈ Ioo 0 1)
    (hr : 0 < r) (hRoot : anchorRadialNumerator r = 0) :
    let z := min 1 (r/c)
    z ∈ Ioc (0:ℝ) 1 ∧ ∀ m ∈ Ioc (0:ℝ) 1, m ≠ z → diagonalCurvature c z < diagonalCurvature c m := by
  intro z
  have hz₀ : 0 < z := lt_min zero_lt_one (div_pos hr hc.1)
  have hz₁ : z ≤ 1 := min_le_left _ _
  have hzr : c*z ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hc.1).mp (min_le_right _ _)
  have hDeriv {m : ℝ} (hm : m ∈ Ioc (0:ℝ) 1) :=
    diagonalCurvature_deriv hm.1 ((mul_le_of_le_one_right hc.1.le hm.2).trans_lt hc.2)
  refine ⟨⟨hz₀,hz₁⟩, ?_⟩
  intro m hm hmz
  rcases lt_or_gt_of_ne hmz with hlt | hgt
  · have hAnti : StrictAntiOn (diagonalCurvature c) (Ioc (0:ℝ) z) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      · intro x hx
        exact (hDeriv ⟨hx.1,hx.2.trans hz₁⟩).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hDeriv ⟨hx.1,hx.2.le.trans hz₁⟩).deriv]
        have hx' := (mul_lt_mul_of_pos_left hx.2 hc.1).trans_le hzr
        have hP : 0 < anchorRadialNumerator (c*x) := hRoot ▸ anchorRadialNumerator_strictAnti hx'
        have hx₀ := hx.1
        have hden := sub_pos.mpr ((mul_le_of_le_one_right hc.1.le
          (hx.2.le.trans hz₁)).trans_lt hc.2)
        exact div_neg_of_neg_of_pos (neg_neg_of_pos hP) (by positivity)
    exact hAnti ⟨hm.1,hlt.le⟩ ⟨hz₀,le_rfl⟩ hlt
  · have hzlt : z < 1 := hgt.trans_le hm.2
    have hzeq : z = r/c := min_eq_right (by
      by_contra! h
      exact hzlt.ne (min_eq_left h.le))
    have hzcr : c*z = r := by rw [hzeq,mul_div_cancel₀ _ hc.1.ne']
    have hMono : StrictMonoOn (diagonalCurvature c) (Icc z 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro x hx
        exact (hDeriv ⟨hz₀.trans_le hx.1,hx.2⟩).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hDeriv ⟨hz₀.trans hx.1,hx.2.le⟩).deriv]
        have hx' : r < c*x := hzcr ▸ mul_lt_mul_of_pos_left hx.1 hc.1
        have hP : anchorRadialNumerator (c*x) < 0 := hRoot ▸ anchorRadialNumerator_strictAnti hx'
        have hx₀ := hz₀.trans hx.1
        have hden := sub_pos.mpr ((mul_le_of_le_one_right hc.1.le hx.2.le).trans_lt hc.2)
        exact div_pos (neg_pos.mpr hP) (by positivity)
    exact hMono ⟨le_rfl,hz₁⟩ ⟨hgt.le,hm.2⟩ hgt

private theorem fixed_mean_hessian_value :
    lineHessian (normalizeCost 1 0 0 (1/2)) (1/2,1) (-7/25,24/25) = 1420488/78125 := by
  have h := normalized_anchor_hessian_formula (1/2) (3/4) (1/4) (17/50) (31/50)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [hessianQuadraticNumerator, meanEntry, mixedEntry, gapEntry] at h
  simpa only [neg_div] using h

/-- The fixed-cap radial minimizer and two obstructions to reduction to the corner. -/
theorem fixed_cap_anchor_radial_threshold :
    let direction : ℝ × ℝ := (Real.sqrt 2 / 2, -(Real.sqrt 2 / 2))
    let read := fun p : ℝ × ℝ =>
      lineHessian (normalizeCost 1 0 0 p.1) (p.2,p.2) direction
    (∀ c m : ℝ, 0 < m → c*m < 1 →
      read (c,m) = diagonalCurvature c m ∧
        HasDerivAt (fun x => read (c,x))
          (-anchorRadialNumerator (c*m)/(2*(1-c*m)^2*m^6)) m) ∧
    (∃ ρ ∈ Ioo (82224/100000:ℝ) (82225/100000),
      anchorRadialNumerator ρ = 0 ∧
      (∀ r, anchorRadialNumerator r = 0 → r = ρ) ∧
      (∀ c ∈ Ioo (0:ℝ) 1,
        let m₀ := min 1 (ρ/c)
        m₀ ∈ Ioc (0:ℝ) 1 ∧
          ∀ m ∈ Ioc (0:ℝ) 1, m ≠ m₀ → read (c,m₀) < read (c,m)) ∧
      (∀ c ∈ Ioo (0:ℝ) 1, ρ < c →
        ∃ u v : ℝ, 0 < u ∧ u < v ∧ v ≤ 1 ∧
          lineHessian (normalizeCost 1 0 0 c) (u,v) direction < read (c,1))) ∧
    lineHessian (normalizeCost 1 0 0 (1/2)) (1/2,1) (-7/25,24/25) < read (1/2,3/4) := by
  intro direction read
  have hRead (c m : ℝ) (hm : 0 < m) (hcm : c*m < 1) :
      read (c,m) = diagonalCurvature c m := normalized_diagonal_second hm hcm
  refine ⟨?_, ?_, ?_⟩
  · intro c m hm hcm
    refine ⟨hRead c m hm hcm, (diagonalCurvature_deriv hm hcm).congr_of_eventuallyEq ?_⟩
    have hContinuous : Continuous (fun x : ℝ => c*x) := by fun_prop
    have hNear := hContinuous.continuousAt (Iio_mem_nhds hcm)
    filter_upwards [hNear,Ioi_mem_nhds hm] with x hx hx₀
    exact hRead c x hx₀ hx
  · obtain ⟨ρ,⟨hρ,hRoot⟩,_⟩ := anchor_radial_root
    have hρ₀ : 0 < ρ := (by norm_num : (0:ℝ) < 82224/100000).trans hρ.1
    refine ⟨ρ,hρ,hRoot,fun r hr => anchorRadialNumerator_strictAnti.injective (hr.trans hRoot.symm),?_,?_⟩
    · intro c hc m₀
      obtain ⟨h₀, h⟩ := diagonalCurvature_unique_minimum hc hρ₀ hRoot
      refine ⟨h₀, ?_⟩
      intro m hm hn
      rw [hRead c m₀ h₀.1 ((mul_le_of_le_one_right hc.1.le h₀.2).trans_lt hc.2),
        hRead c m hm.1 ((mul_le_of_le_one_right hc.1.le hm.2).trans_lt hc.2)]
      exact h m hm hn
    · intro c hc hr
      let m := min 1 (ρ/c)
      obtain ⟨hm, hMin⟩ := diagonalCurvature_unique_minimum hc hρ₀ hRoot
      have hm₀ : 0 < m := hm.1
      have hm₁ : m < 1 := (min_le_right _ _).trans_lt ((div_lt_one hc.1).mpr hr)
      have hImproves := hMin 1 ⟨zero_lt_one, le_rfl⟩ hm₁.ne'
      obtain ⟨z,hz₀,hgap,hz₁,hBetter⟩ :=
        nearby_off_diagonal hc.1 hc.2 hm₀ hm₁ hImproves
      refine ⟨z.1,z.2,hz₀,hgap,hz₁,?_⟩
      rw [hRead c 1 (by norm_num) (by simpa using hc.2)]
      exact hBetter
  · rw [fixed_mean_hessian_value, hRead (1/2) (3/4) (by norm_num) (by norm_num)]
    norm_num [diagonalCurvature]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
