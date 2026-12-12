/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapAnchorRadial
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapAnchorRadial
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.Polynomial]
   utility: none
   digest: The diagonal anchor curvature changes its minimizing depth at a unique fixed cap. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSubcriticalDeterminant
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSupercriticalDeterminant
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The pure-anchor curvature along the colliding depths at a fixed cap. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set Topology Polynomial
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
  (anchorDomain anchorHessian_continuousAt)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial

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

private theorem strict_quadratic_of_minors {A B D a b : ℝ}
    (hD : 0 < D) (hDet : 0 < A*D-B^2) (hDirection : 0 < a^2+b^2) :
    0 < a^2*A + 2*a*b*B + b^2*D := by
  have hIdentity : (a^2*A + 2*a*b*B + b^2*D)*D =
      a^2*(A*D-B^2) + (a*B+b*D)^2 := by ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hIdentity]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by rintro rfl; simp [ha] at hDirection
    simpa [ha] using sq_pos_of_ne_zero (mul_ne_zero hb hD.ne')
  · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero ha) hDet) (sq_nonneg _)

private theorem normalized_anchor_hessian_gt_of_minors (c m g : ℝ) (d : ℝ × ℝ) (q : ℝ)
    (hm : 0 < m) (hmg : |g| < m) (hcm : c*m < 1) (hd : euclideanSquare d = 1)
    (hGap : 0 < gapEntry (c*m) (g/m) - 2*q*(m^5*(1-c*m)^3*(1-(g/m)^2)^4))
    (hDet : 0 < (meanEntry (c*m) (g/m) - 2*q*(m^5*(1-c*m)^3*(1-(g/m)^2)^4)) *
      (gapEntry (c*m) (g/m) - 2*q*(m^5*(1-c*m)^3*(1-(g/m)^2)^4)) -
      (mixedEntry (c*m) (g/m))^2) :
    q < lineHessian (normalizeCost 1 0 0 c) (m-g,m+g) d := by
  let a := (d.1+d.2)/2
  let b := (d.2-d.1)/2
  let den := m^5*(1-c*m)^3*(1-(g/m)^2)^4
  have hab : (a-b,a+b) = d := by apply Prod.ext <;> dsimp [a,b] <;> ring
  have hUnit : a^2+b^2 = 1/2 := by
    change d.1^2+d.2^2 = 1 at hd
    dsimp [a,b]
    nlinarith only [hd]
  have hDen : 0 < den := by
    have hc := sub_pos.mpr hcm
    have hOne : |g/m| < 1 := by rwa [abs_div, abs_of_pos hm, div_lt_one hm]
    have hsq := (sq_lt_sq₀ (abs_nonneg (g/m)) zero_le_one).mpr hOne
    rw [sq_abs, one_pow] at hsq
    have hg := sub_pos.mpr hsq
    unfold den
    positivity
  rw [← hab, normalized_anchor_hessian_formula c m g a b hm hmg hcm, lt_div_iff₀ hDen]
  have h := strict_quadratic_of_minors (a := a) (b := b) hGap hDet (hUnit ▸ by norm_num)
  unfold hessianQuadraticNumerator
  have hShift : q*den = 2*q*den*(a^2+b^2) := by rw [hUnit]; ring
  rw [hShift]
  change 0 < a^2*(meanEntry (c*m) (g/m)-2*q*den)+2*a*b*mixedEntry (c*m) (g/m)+
    b^2*(gapEntry (c*m) (g/m)-2*q*den) at h
  linarith only [h]

private def scaledMeanEntry (X Y s Z : ℝ) : ℝ :=
  6*X^4*(s^4*Z^2+6*s^2*Z^4+Z^6)
  + X^3*Y*(s^6-22*s^4*Z^2-99*s^2*Z^4-24*Z^6)
  + X^2*Y^2*(18*s^4*Z^2+108*s^2*Z^4+66*Z^6)
  + X*Y^3*(-s^4*Z^2-74*s^2*Z^4-69*Z^6)
  + 24*Y^4*(s^2*Z^4+Z^6)

private theorem scaledMeanEntry_identity (X Y s Z : ℝ) (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    meanEntry (X/Y) (s/Z) = 1 * scaledMeanEntry X Y s Z / (Y^4*Z^6) := by
  unfold meanEntry scaledMeanEntry
  field_simp [hY,hZ]
  ring

private def scaledMixedEntry (X Y s Z : ℝ) : ℝ :=
  24*X^3*(s^3*Z^2+s*Z^4)
  + X^2*Y*(-s^5-42*s^3*Z^2-53*s*Z^4)
  + X*Y^2*(20*s^3*Z^2+76*s*Z^4)
  - Y^3*(8*s^3*Z^2+40*s*Z^4)

private theorem scaledMixedEntry_identity (X Y s Z : ℝ) (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    mixedEntry (X/Y) (s/Z) = (1-X/Y) * scaledMixedEntry X Y s Z / (Y^3*Z^5) := by
  unfold mixedEntry scaledMixedEntry
  field_simp [hY,hZ]
  ring

private def scaledGapEntry (X Y s Z : ℝ) : ℝ :=
  6*X^2*(s^4+6*s^2*Z^2+Z^4)
  - X*Y*(3*s^4+38*s^2*Z^2+7*Z^4)
  + Y^2*(40*s^2*Z^2+8*Z^4)

private theorem scaledGapEntry_identity (X Y s Z : ℝ) (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    gapEntry (X/Y) (s/Z) = (1-X/Y)^2 * scaledGapEntry X Y s Z / (Y^2*Z^4) := by
  unfold gapEntry scaledGapEntry
  field_simp [hY,hZ]
  ring

private theorem supercritical_scaled_det (root r s X : ℝ)
    (hY : 0 < 24*(1+r)) (hZ : 0 < 1+s) (hX : X < 24*(1+r)) :
    let Y := 24*(1+r)
    let Z := 1+s
    let V := 1+2*s
    let L := Y-X
    let x := X/Y
    let t := s/Z
    let K := (24-root)*root^5
    let Q := (8*24^2-7*24*root+6*root^2)*24^4
    let shift := Q*x^5*(1-x)^3*(1-t^2)^4
    let a := K*Y^4*Z^2*scaledMeanEntry X Y s Z-Q*X^5*L^3*V^4
    let d := K*Y^4*Z^4*scaledGapEntry X Y s Z-Q*X^5*L*V^4
    let b := K*Y^4*Z^3*scaledMixedEntry X Y s Z
    (Y^8*Z^8)^2 * ((K*meanEntry x t-shift)*(K*gapEntry x t-shift)-(K*mixedEntry x t)^2) =
      L^2*(a*d-b^2) := by
  intro Y Z V L x t K Q shift a d b
  have hY : 0 < Y := hY
  have hZ : 0 < Z := hZ
  have hL : 0 < L := sub_pos.mpr hX
  have hx : 1-x = L/Y := by dsimp [x,L]; rw [sub_div,div_self hY.ne']
  have ht : 1-t^2 = V/Z^2 := by
    dsimp only [t]
    field_simp [hZ.ne']
    dsimp [V,Z]
    ring
  have hShift : Y^8*Z^8*shift = Q*X^5*L^3*V^4 := by
    dsimp only [shift]
    rw [ht,hx]
    dsimp only [x]
    field_simp [hY.ne',hZ.ne']
    <;> ring
  have ha : (Y^8*Z^8)*(K*meanEntry x t-shift) = a := by
    rw [mul_sub, hShift]
    dsimp only [x,t,a]
    rw [scaledMeanEntry_identity X Y s Z hY.ne' hZ.ne']
    field_simp [hY.ne',hZ.ne']
    <;> ring
  have hd : (Y^8*Z^8)*(K*gapEntry x t-shift) = L^2*d := by
    rw [mul_sub, hShift]
    dsimp only [x,t,d]
    rw [scaledGapEntry_identity X Y s Z hY.ne' hZ.ne']
    field_simp [hY.ne',hZ.ne']
    <;> ring
  have hb : (Y^8*Z^8)*(K*mixedEntry x t) = L*b := by
    dsimp only [x,t,b]
    rw [scaledMixedEntry_identity X Y s Z hY.ne' hZ.ne']
    field_simp [hY.ne',hZ.ne']
    <;> ring
  have scaleDet (factor A D B : ℝ) :
      factor^2*(A*D-B^2) = (factor*A)*(factor*D)-(factor*B)^2 := by ring
  calc
    _ = ((Y^8*Z^8)*(K*meanEntry x t-shift))*((Y^8*Z^8)*(K*gapEntry x t-shift)) -
        ((Y^8*Z^8)*(K*mixedEntry x t))^2 := scaleDet _ _ _ _
    _ = L^2*(a*d-b^2) := by
      have regroup (l a d b : ℝ) : a*(l^2*d)-(l*b)^2 = l^2*(a*d-b^2) := by ring
      rw [ha,hd,hb]
      exact regroup _ _ _ _

private theorem scaled_certificate_form (above : Bool) (root r s : ℝ) :
    let Y := 24*(1+r)
    let Z := 1+s
    let V := 1+2*s
    let X := if above then root+24*r else root
    let L := Y-X
    let K := (24-root)*root^5
    let Q := (8*24^2-7*24*root+6*root^2)*24^4
    let a := K*Y^4*Z^2*scaledMeanEntry X Y s Z-Q*X^5*L^3*V^4
    let d := K*Y^4*Z^4*scaledGapEntry X Y s Z-Q*X^5*L*V^4
    let b := K*Y^4*Z^3*scaledMixedEntry X Y s Z
    a*d-b^2 = FixedCapSupercriticalDeterminant.clearedDeterminant above root r s := by
  intro Y Z V X L K Q a d b
  let A := 6*X^4*(s^4*Z^2+6*s^2*Z^4+Z^6)
    + X^3*Y*(s^6-22*s^4*Z^2-99*s^2*Z^4-24*Z^6)
    + X^2*Y^2*(18*s^4*Z^2+108*s^2*Z^4+66*Z^6)
    + X*Y^3*(-s^4*Z^2-74*s^2*Z^4-69*Z^6)
    + 24*Y^4*(s^2*Z^4+Z^6)
  let B := 24*X^3*(s^3*Z^2+s*Z^4)
    + X^2*Y*(-s^5-42*s^3*Z^2-53*s*Z^4)
    + X*Y^2*(20*s^3*Z^2+76*s*Z^4)
    - Y^3*(8*s^3*Z^2+40*s*Z^4)
  let D := 6*X^2*(s^4+6*s^2*Z^2+Z^4)
    - X*Y*(3*s^4+38*s^2*Z^2+7*Z^4)
    + Y^2*(40*s^2*Z^2+8*Z^4)

  rfl

set_option maxHeartbeats 800000 in
private theorem supercritical_shifted_det {rho x t : ℝ}
    (hrho : 40-76*rho+53*rho^2-24*rho^3 = 0)
    (hlo : (1379505617481/1677721600000 : ℝ) ≤ rho)
    (hhi : rho ≤ (689752808741/838860800000 : ℝ))
    (hx : x ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    let K := (1-rho)*rho^5
    let shift := (8-7*rho+6*rho^2)*x^5*(1-x)^3*(1-t^2)^4
    0 < (K*meanEntry x t-shift)*(K*gapEntry x t-shift)-(K*mixedEntry x t)^2 := by
  intro K shift
  let root := 24*rho
  have hRoot : root^3 = 53*root^2 - 1824*root + 23040 := by
    dsimp only [root]
    linear_combination -576*hrho
  have hRootLo : (24*(1379505617481/1677721600000) : ℝ) ≤ root := by
    have := mul_le_mul_of_nonneg_left hlo (by norm_num : (0 : ℝ) ≤ 24)
    exact this
  have hRootHi : root ≤ (24*(689752808741/838860800000) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hhi (by norm_num : (0 : ℝ) ≤ 24)
    exact this
  let s := t/(1-t)
  have hs : 0 < s := div_pos ht.1 (sub_pos.mpr ht.2)
  have hZ : 0 < 1+s := by positivity
  have htEq : s/(1+s) = t := by
    apply (div_eq_iff hZ.ne').mpr
    dsimp only [s]
    field_simp [ne_of_gt (sub_pos.mpr ht.2)]
    ring
  have shifted_of_certificate (above : Bool) (r : ℝ) (hr : 0 ≤ r)
      (hX : (if above then root+24*r else root)/(24*(1+r)) = x) :
      0 < (K*meanEntry x t-shift)*(K*gapEntry x t-shift)-(K*mixedEntry x t)^2 := by
    let X := if above then root+24*r else root
    let Y := 24*(1+r)
    let Z := 1+s
    let L := Y-X
    have hY : 0 < Y := by dsimp only [Y]; positivity
    have hX' : X < Y := by
      have hMul : x*Y = X := ((div_eq_iff hY.ne').mp hX).symm
      rw [← hMul]
      exact mul_lt_of_lt_one_left hY hx.2
    have hL : 0 < L := sub_pos.mpr hX'
    have hClear := FixedCapSupercriticalDeterminant.cleared_determinant_pos above hRoot
      (by
        change ((24*(1379505617481/1677721600000) : ℚ) : ℝ) ≤ root
        push_cast
        exact hRootLo)
      (by
        change root ≤ ((24*(689752808741/838860800000) : ℚ) : ℝ)
        push_cast
        exact hRootHi) hr hs
    have hIdentity := supercritical_scaled_det root r s X hY hZ hX'
    dsimp only at hIdentity
    have hRepack := scaled_certificate_form above root r s
    change
      (Y^8*Z^8)^2 *
        (((24-root)*root^5*meanEntry (X/Y) (s/Z) -
          (8*24^2-7*24*root+6*root^2)*24^4*(X/Y)^5*(1-X/Y)^3*(1-(s/Z)^2)^4)*
         ((24-root)*root^5*gapEntry (X/Y) (s/Z) -
          (8*24^2-7*24*root+6*root^2)*24^4*(X/Y)^5*(1-X/Y)^3*(1-(s/Z)^2)^4) -
          ((24-root)*root^5*mixedEntry (X/Y) (s/Z))^2) =
      L^2 * _ at hIdentity
    rw [hRepack, hX, htEq] at hIdentity
    have hK : (24-root)*root^5 = 24^6*K := by dsimp only [root,K]; ring
    have hQ : (8*24^2-7*24*root+6*root^2)*24^4*x^5*(1-x)^3*(1-t^2)^4 =
        24^6*shift := by dsimp only [root,shift]; ring
    rw [hK, hQ] at hIdentity
    have hFact (f a d b q : ℝ) :
        (f*a-f*q)*(f*d-f*q)-(f*b)^2 = f^2*((a-q)*(d-q)-b^2) := by ring
    simp only [mul_assoc] at hIdentity
    rw [hFact] at hIdentity
    have hProd : 0 < (Y^8*Z^8)^2 * ((24 : ℝ)^6)^2 *
        ((K*meanEntry x t-shift)*(K*gapEntry x t-shift)-(K*mixedEntry x t)^2) := by
      rw [mul_assoc,hIdentity]
      exact mul_pos (sq_pos_of_pos hL) hClear
    exact pos_of_mul_pos_right hProd (by positivity)
  by_cases h : x ≤ rho
  · let r := rho/x-1
    have hr : 0 ≤ r := sub_nonneg.mpr ((one_le_div hx.1).mpr h)
    apply shifted_of_certificate false r hr
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hR : 0 < 24*(1+r) := by positivity
    apply (div_eq_iff hR.ne').mpr
    dsimp only [root,r]
    field_simp [hx.1.ne']
    ring
  · let r := (x-rho)/(1-x)
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))) (sub_nonneg.mpr hx.2.le)
    apply shifted_of_certificate true r hr
    simp only [↓reduceIte]
    have hR : 0 < 24*(1+r) := by positivity
    apply (div_eq_iff hR.ne').mpr
    dsimp only [root,r]
    field_simp [ne_of_gt (sub_pos.mpr hx.2)]
    ring

private theorem gapEntry_strict_of_diagonal_bound {x t k : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (ht : 0 < t) (ht1 : t < 1) (hk : 0 ≤ k)
    (hdiag : k*(1-x) ≤ 6*x^2 - 7*x + 8) :
    0 < gapEntry x t - k*(1-x)^3*(1-t^2)^4 := by
  have hB : -3 ≤ 6*x^2 - 3*x := by nlinarith [sq_nonneg x]
  have hC : 4 ≤ 36*x^2 - 38*x + 40 := by nlinarith [sq_nonneg (1-x)]
  have hT : t^2 < 1 := by nlinarith
  have hGain : 0 < (6*x^2 - 3*x)*t^2 + (36*x^2 - 38*x + 40) := by
    nlinarith [mul_le_mul_of_nonneg_right hB (sq_nonneg t)]
  have hAtt : (1-t^2)^4 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (sub_nonneg.mpr hT.le) (show 1-t^2 ≤ 1 by nlinarith) 4
  have hK : 0 ≤ k*(1-x) := mul_nonneg hk (sub_nonneg.mpr hx1.le)
  have hMin : k*(1-x)*(1-t^2)^4 ≤ 6*x^2 - 7*x + 8 := by
    exact (mul_le_of_le_one_right hK hAtt).trans hdiag
  rw [gapEntry]
  have hPos : 0 < (1-x)^2*((6*x^2 - 3*x)*t^2 + (36*x^2 - 38*x + 40))*t^2 := by
    positivity
  have hLower := mul_le_mul_of_nonneg_left hMin (sq_nonneg (1-x))
  nlinarith only [hPos, hLower]

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
  (anchorRadialNumerator diagonalCurvature fixed_cap_anchor_radial_threshold)

private theorem root_bracket {rho : ℝ} (hUnique : ∀ r, anchorRadialNumerator r = 0 → r = rho) :
    (1379505617481/1677721600000 : ℝ) ≤ rho ∧ rho ≤ (689752808741/838860800000 : ℝ) := by
  let a : ℝ := 1379505617481/1677721600000
  let b : ℝ := 689752808741/838860800000
  have hab : a ≤ b := by norm_num [a,b]
  have ha : 0 ≤ anchorRadialNumerator a := by norm_num [anchorRadialNumerator,a]
  have hb : anchorRadialNumerator b ≤ 0 := by norm_num [anchorRadialNumerator,b]
  have hC : Continuous anchorRadialNumerator := by unfold anchorRadialNumerator; fun_prop
  obtain ⟨r,hr,heq⟩ := intermediate_value_Icc' hab hC.continuousOn ⟨hb,ha⟩
  simpa only [hUnique r heq, mem_Icc, a, b] using hr

set_option maxHeartbeats 800000 in
private theorem fixedCap_supercritical_strict {rho c m g : ℝ} {d : ℝ × ℝ}
    (hRho : rho ∈ Ioo (82224/100000 : ℝ) (82225/100000))
    (hRoot : anchorRadialNumerator rho = 0)
    (hUnique : ∀ r, anchorRadialNumerator r = 0 → r = rho)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hSuper : rho ≤ c)
    (hm : m ∈ Ioc (0 : ℝ) 1) (hg : 0 < g) (hgm : g < m)
    (hd : euclideanSquare d = 1) :
    diagonalCurvature c (rho/c) < lineHessian (normalizeCost 1 0 0 c) (m-g,m+g) d := by
  let x := c*m
  let t := g/m
  let q := diagonalCurvature c (rho/c)
  have hx : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hc.1 hm.1, (mul_le_of_le_one_right hc.1.le hm.2).trans_lt hc.2⟩
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hg hm.1, (div_lt_one hm.1).mpr hgm⟩
  have h0 : 0 < rho := (by norm_num : (0:ℝ) < 82224/100000).trans hRho.1
  have h1 : rho < 1 := hRho.2.trans (by norm_num)
  let K := (1-rho)*rho^5
  have hK : 0 < K := mul_pos (sub_pos.mpr h1) (pow_pos h0 _)
  have hc0 := hc.1
  have hm0 := hm.1
  have hRhoGap := sub_pos.mpr h1
  have hDen : 0 < 2*(1-rho)*(rho/c)^5 := by positivity
  have hCancel : c*(rho/c) = rho := by field_simp [hc.1.ne']
  have hQ : q = (8-7*rho+6*rho^2)/(2*(1-rho)*(rho/c)^5) := by
    simp only [q,diagonalCurvature,mul_assoc 7 c (rho/c),hCancel]
  have hq : 0 < q := by
    rw [hQ]
    exact div_pos (by nlinarith [sq_nonneg rho]) hDen
  have hMin : q ≤ diagonalCurvature c m := by
    obtain ⟨r,hr,hrRoot,_, hOpt,_⟩ := fixed_cap_anchor_radial_threshold.2.1
    have hEq := hUnique r hrRoot
    subst r
    have hRC : rho/c ≤ 1 := (div_le_one hc.1).mpr hSuper
    obtain ⟨hm0,hstrict⟩ := hOpt c hc
    dsimp only at hm0 hstrict
    rw [min_eq_right hRC] at hm0 hstrict
    have hRhoEq := (fixed_cap_anchor_radial_threshold.1 c (rho/c) hm0.1
      ((mul_le_of_le_one_right hc.1.le hm0.2).trans_lt hc.2)).1
    have hMEq := (fixed_cap_anchor_radial_threshold.1 c m hm.1 hx.2).1
    by_cases h : m = rho/c
    · simp [q, h]
    · specialize hstrict m hm h
      dsimp only at hRhoEq hMEq
      rw [hRhoEq, hMEq] at hstrict
      exact hstrict.le
  have hD0 : (2*q*m^5)*(1-x) ≤ 6*x^2 - 7*x + 8 := by
    have hPos : 0 < 2*(1-x)*m^5 := by have h := sub_pos.mpr hx.2; positivity
    have h := (le_div_iff₀ hPos).mp hMin
    nlinarith only [h]
  have hGap := gapEntry_strict_of_diagonal_bound hx.1 hx.2 ht.1 ht.2
    (show 0 ≤ 2*q*m^5 by positivity) hD0
  obtain ⟨hlo,hhi⟩ := root_bracket hUnique
  have hRaw := supercritical_shifted_det (show 40-76*rho+53*rho^2-24*rho^3 = 0 from hRoot)
    hlo hhi hx ht
  dsimp only at hRaw
  let s := 2*q*(m^5*(1-x)^3*(1-t^2)^4)
  have hScale : K*s = (8-7*rho+6*rho^2)*x^5*(1-x)^3*(1-t^2)^4 := by
    dsimp only [s]
    rw [hQ]
    dsimp only [K,x]
    field_simp [hc.1.ne',h0.ne', (sub_pos.mpr h1).ne']
  have hDet : 0 < (meanEntry x t-s)*(gapEntry x t-s)-(mixedEntry x t)^2 := by
    apply pos_of_mul_pos_right _ (sq_nonneg K)
    rw [show ∀ K a d b s : ℝ, K^2*((a-s)*(d-s)-b^2) =
      (K*a-K*s)*(K*d-K*s)-(K*b)^2 from by intros; ring, hScale]
    exact hRaw
  apply normalized_anchor_hessian_gt_of_minors c m g d q hm.1
    (by rwa [abs_of_pos hg]) hx.2 hd
  · change 0 < gapEntry x t-s
    dsimp only [s]
    convert hGap using 1 <;> ring
  · exact hDet

private theorem separated_approximation {c m target : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hm : m ∈ Ioc (0 : ℝ) 1) (hTarget : diagonalCurvature c m < target) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ v ≤ 1 ∧
      lineHessian (normalizeCost 1 0 0 c) (u,v) (Real.sqrt 2/2,-(Real.sqrt 2/2)) < target := by
  let d : ℝ × ℝ := (Real.sqrt 2/2,-(Real.sqrt 2/2))
  have hcm : c*m < 1 := (mul_le_of_le_one_right hc.1.le hm.2).trans_lt hc.2
  have hPoint : (c,(m,m)) ∈ anchorDomain := ⟨hm.1, hm.1, by linarith⟩
  have h := anchorHessian_continuousAt (α := 1) (d := d) hPoint
  let path := fun r : ℝ => (c, ((m-2*r,m-r), d))
  have hPath : ContinuousAt path (0 : ℝ) := by dsimp [path]; fun_prop
  have h' := (show ContinuousAt _ (path 0) from by simpa [path] using h).comp hPath
  let F := fun r : ℝ => lineHessian (normalizeCost 1 0 0 c) (m-2*r,m-r) d
  have hF : ContinuousAt F 0 := h'
  have hDiagonal := (fixed_cap_anchor_radial_threshold.1 c m hm.1 hcm).1
  have h0 : F 0 < target := by
    simpa [F, d, hDiagonal] using hTarget
  have hSmall := hF.eventually (Iio_mem_nhds h0)
  have hevent : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < m/2 ∧ F r < target := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hm.1)),
      nhdsWithin_le_nhds hSmall] with r hr hb hF
    exact ⟨hr,hb,hF⟩
  obtain ⟨r,hr,hb,hF⟩ := hevent.exists
  exact ⟨m-2*r,m-r,by linarith,by linarith,by linarith [hm.2],hF⟩

private theorem anti_diagonal_unit :
    euclideanSquare (Real.sqrt 2/2,-(Real.sqrt 2/2)) = 1 := by
  unfold euclideanSquare
  dsimp
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith only [hs]

private theorem subcritical_scaled_entries (c s w : ℝ) (hc : c < 1)
    (hs : 0 ≤ s) (hw : 0 ≤ w) :
    let Z := 1+s
    let a := 1+w
    let b := 1+2*s
    let Y := a*b
    let X := c*Z
    let L := Y-X
    let K := (1-c)*a^8*b^4*Z^6
    let sh := (8-7*c+6*c^2)/(1-c)*(Z/Y)^5*(1-X/Y)^3*(1-(s/Z)^2)^4
    let mean := (1-c)*a^4*scaledMeanEntry X Y s Z - (8-7*c+6*c^2)*L^3*Z^3
    let mixed := (1-c)*a^4*scaledMixedEntry X Y s Z
    let gap := (1-c)*a^4*scaledGapEntry X Y s Z - (8-7*c+6*c^2)*L*Z
    K*(meanEntry (X/Y) (s/Z)-sh) = mean ∧
      K*mixedEntry (X/Y) (s/Z) = L*Z*mixed ∧
      K*(gapEntry (X/Y) (s/Z)-sh) = L^2*Z^2*gap := by
  intro Z a b Y X L K sh mean mixed gap
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hY : 0 < Y := mul_pos ha hb
  have hC : 0 < 1-c := sub_pos.mpr hc
  have hL : 1-X/Y = L/Y := by dsimp only [L]; rw [sub_div, div_self hY.ne']
  have hB : 1-(s/Z)^2 = b/Z^2 := by
    field_simp [hZ.ne']
    dsimp [Z,b]
    ring
  have hK : K*sh = (8-7*c+6*c^2)*L^3*Z^3 := by
    dsimp only [sh]
    rw [hL,hB]
    dsimp only [K,Y]
    field_simp [ha.ne',hb.ne',hZ.ne',hC.ne']
  have hMean : K * meanEntry (X/Y) (s/Z) = (1-c)*a^4*scaledMeanEntry X Y s Z := by
    rw [scaledMeanEntry_identity _ _ _ _ hY.ne' hZ.ne']
    dsimp only [K,Y]
    field_simp [ha.ne',hb.ne',hZ.ne']
  have hMixed : K * mixedEntry (X/Y) (s/Z) = L*Z*mixed := by
    rw [scaledMixedEntry_identity _ _ _ _ hY.ne' hZ.ne',hL]
    dsimp only [K,mixed,Y]
    field_simp [ha.ne',hb.ne',hZ.ne']
  have hGap : K * gapEntry (X/Y) (s/Z) = L^2*Z^2*((1-c)*a^4*scaledGapEntry X Y s Z) := by
    rw [scaledGapEntry_identity _ _ _ _ hY.ne' hZ.ne',hL]
    dsimp only [K,Y]
    field_simp [ha.ne',hb.ne',hZ.ne']
  refine ⟨?_,hMixed,?_⟩
  · rw [mul_sub,hMean,hK]
  · rw [mul_sub,hGap,hK]
    dsimp only [gap]
    ring

private theorem scaled_det_positive {K L Z A D B a d b : ℝ}
    (_hK : 0 < K) (hL : 0 < L) (hZ : 0 < Z)
    (hA : K*A = a) (hD : K*D = L^2*Z^2*d) (hB : K*B = L*Z*b)
    (hDet : 0 < a*d-b^2) : 0 < A*D-B^2 := by
  apply pos_of_mul_pos_right _ (sq_nonneg K)
  calc
    0 < L^2*Z^2*(a*d-b^2) := mul_pos (by positivity) hDet
    _ = a*(L^2*Z^2*d) - (L*Z*b)^2 := by ring
    _ = (K*A)*(K*D) - (K*B)^2 := by rw [hA,hD,hB]
    _ = K^2*(A*D-B^2) := by ring

set_option maxHeartbeats 500000 in
private theorem subcritical_hessian_gt (c m g : ℝ) (d : ℝ × ℝ)
    (hc : c < 1) (hm : 0 < m) (hg : 0 < g) (hmg : g < m) (hv : m+g ≤ 1) (hcm : c*m < 1)
    (hd : euclideanSquare d = 1)
    (hGap : 0 < gapEntry (c*m) (g/m) -
      2*((8-7*c+6*c^2)/(2*(1-c)))*(m^5*(1-c*m)^3*(1-(g/m)^2)^4))
    (hCert : ∀ s w : ℝ, 0 < s → 0 ≤ w →
      let Z := 1+s
      let a := 1+w
      let b := 1+2*s
      let Y := a*b
      let X := c*Z
      let L := Y-X
      let mean := (1-c)*a^4*scaledMeanEntry X Y s Z - (8-7*c+6*c^2)*L^3*Z^3
      let mixed := (1-c)*a^4*scaledMixedEntry X Y s Z
      let gap := (1-c)*a^4*scaledGapEntry X Y s Z - (8-7*c+6*c^2)*L*Z
      0 < mean*gap-mixed^2) :
    (8-7*c+6*c^2)/(2*(1-c)) < lineHessian (normalizeCost 1 0 0 c) (m-g,m+g) d := by
  let s := g/(m-g)
  let w := (1-(m+g))/(m+g)
  let Z := 1+s
  let a := 1+w
  let b := 1+2*s
  let Y := a*b
  let X := c*Z
  let L := Y-X
  let K := (1-c)*a^8*b^4*Z^6
  let Q := (8-7*c+6*c^2)/(2*(1-c))
  let sh := (8-7*c+6*c^2)/(1-c)*(Z/Y)^5*(1-X/Y)^3*(1-(s/Z)^2)^4
  let mean := (1-c)*a^4*scaledMeanEntry X Y s Z - (8-7*c+6*c^2)*L^3*Z^3
  let mixed := (1-c)*a^4*scaledMixedEntry X Y s Z
  let gap := (1-c)*a^4*scaledGapEntry X Y s Z - (8-7*c+6*c^2)*L*Z
  have hLow : 0 < m-g := sub_pos.mpr hmg
  have hHigh : 0 < m+g := by positivity
  have hs : 0 < s := div_pos hg hLow
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hv) hHigh.le
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hY : 0 < Y := mul_pos ha hb
  have hC : 0 < 1-c := sub_pos.mpr hc
  have hK : 0 < K := by dsimp [K]; positivity
  have hDepth : Z/Y = m := by
    apply (div_eq_iff hY.ne').mpr
    dsimp [Z,Y,a,b,s,w]
    field_simp [hLow.ne',hHigh.ne']
    ring
  have hX : X/Y = c*m := by
    change c*Z/Y = c*m
    rw [mul_div_assoc,hDepth]
  have hT : s/Z = g/m := by
    apply (div_eq_div_iff hZ.ne' hm.ne').mpr
    dsimp [s,Z]
    field_simp [hLow.ne']
    ring
  have hSh : sh = 2*Q*(m^5*(1-c*m)^3*(1-(g/m)^2)^4) := by
    dsimp only [sh,Q]
    rw [hDepth,hX,hT]
    field_simp [hC.ne']
  have hL : 0 < L := by
    change 0 < Y-X
    have Z := mul_pos (sub_pos.mpr hcm) hY
    have h : c*m*Y = X := (div_eq_iff hY.ne').mp hX |>.symm
    linarith [Z,h]
  have ⟨hMean,hMixed,hGapIdentity⟩ := subcritical_scaled_entries c s w hc hs.le hw
  have hDet := hCert s w hs hw
  change K*(meanEntry (X/Y) (s/Z)-sh) = mean at hMean
  change K*mixedEntry (X/Y) (s/Z) = L*Z*mixed at hMixed
  change K*(gapEntry (X/Y) (s/Z)-sh) = L^2*Z^2*gap at hGapIdentity
  change 0 < mean*gap-mixed^2 at hDet
  have hAbs : |g| < m := by rwa [abs_of_pos hg]
  apply normalized_anchor_hessian_gt_of_minors c m g d Q hm hAbs hcm hd
  · exact hGap
  · rw [← hSh,← hX,← hT]
    exact scaled_det_positive hK hL hZ hMean hGapIdentity hMixed hDet

private theorem scaleMean (q X Y s Z : ℝ) :
    scaledMeanEntry (q*X) (q*Y) s Z = q^4*scaledMeanEntry X Y s Z := by
  unfold scaledMeanEntry; ring

private theorem scaleMixed (q X Y s Z : ℝ) :
    scaledMixedEntry (q*X) (q*Y) s Z = q^3*scaledMixedEntry X Y s Z := by
  unfold scaledMixedEntry; ring

private theorem scaleGap (q X Y s Z : ℝ) :
    scaledGapEntry (q*X) (q*Y) s Z = q^2*scaledGapEntry X Y s Z := by
  unfold scaledGapEntry; ring

private theorem subcritical_homogeneity (T C s w : ℝ) (hT : T ≠ 0) :
    let c := C/T
    let Z := 1+s
    let a := 1+w
    let Y := a*(1+2*s)
    let X := c*Z
    let L := Y-X
    let k := (1-c)*a^4
    let Q := 8-7*c+6*c^2
    let A := k*scaledMeanEntry X Y s Z-Q*L^3*Z^3
    let D := k*scaledGapEntry X Y s Z-Q*L*Z
    let B := k*scaledMixedEntry X Y s Z
    let U := (T-C)*a^4
    let V := 8*T^2-7*C*T+6*C^2
    let A' := U*scaledMeanEntry (C*Z) (T*Y) s Z-V*(T*L)^3*Z^3
    let D' := U*scaledGapEntry (C*Z) (T*Y) s Z-V*(T*L)*Z
    let B' := U*scaledMixedEntry (C*Z) (T*Y) s Z
    T^8*(A*D-B^2) = A'*D'-B'^2 := by
  intro c Z a Y X L k Q A D B U V A' D' B'
  have hX : C*Z = T*X := by dsimp only [X,c]; field_simp
  have hU : U = T*k := by dsimp only [U,k,c]; field_simp
  have hV : V = T^2*Q := by dsimp only [V,Q,c]; field_simp
  have hA : A' = T^5*A := by
    dsimp only [A',A]
    rw [hX,scaleMean,hU,hV]
    have fact (T k e Q L Z : ℝ) :
        T*k*(T^4*e)-(T^2*Q)*(T*L)^3*Z^3 = T^5*(k*e-Q*L^3*Z^3) := by ring
    exact fact _ _ _ _ _ _
  have hD : D' = T^3*D := by
    dsimp only [D',D]
    rw [hX,scaleGap,hU,hV]
    have fact (T k e Q L Z : ℝ) :
        T*k*(T^2*e)-(T^2*Q)*(T*L)*Z = T^3*(k*e-Q*L*Z) := by ring
    exact fact _ _ _ _ _ _
  have hB : B' = T^4*B := by
    dsimp only [B',B]
    rw [hX,scaleMixed,hU]
    have fact (T k e : ℝ) : T*k*(T^3*e) = T^4*(k*e) := by ring
    exact fact _ _ _
  rw [hA,hD,hB]
  have fact (T A D B : ℝ) : T^8*(A*D-B^2) = (T^5*A)*(T^3*D)-(T^4*B)^2 := by ring
  exact fact _ _ _ _

set_option maxHeartbeats 1600000 in
private theorem subcritical_scaled_det {rho c s w : ℝ}
    (hRho : rho ∈ Ioo (82224/100000 : ℝ) (82225/100000))
    (hRoot : anchorRadialNumerator rho = 0) (hc : 0 < c) (hSub : c < rho)
    (hs : 0 < s) (hw : 0 ≤ w) :
    let Z := 1+s
    let a := 1+w
    let Y := a*(1+2*s)
    let X := c*Z
    let L := Y-X
    let k := (1-c)*a^4
    let Q := 8-7*c+6*c^2
    let A := k*scaledMeanEntry X Y s Z-Q*L^3*Z^3
    let D := k*scaledGapEntry X Y s Z-Q*L*Z
    let B := k*scaledMixedEntry X Y s Z
    0 < A*D-B^2 := by
  let r := c/(rho-c)
  let z := 24*rho
  let T := 24*(1+r)
  let C := z*r
  have hr : 0 ≤ r := div_nonneg hc.le (sub_nonneg.mpr hSub.le)
  have hT : 0 < T := by dsimp [T]; positivity
  have hz : z^3 = 53*z^2 - 1824*z + 23040 := by
    unfold anchorRadialNumerator at hRoot
    dsimp only [z]
    linear_combination -576*hRoot
  have hlo : 24*(82224/100000) ≤ z :=
    mul_le_mul_of_nonneg_left hRho.1.le (by norm_num)
  have hhi : z ≤ 24*(82225/100000) :=
    mul_le_mul_of_nonneg_left hRho.2.le (by norm_num)
  have hC : C/T = c := by
    apply (div_eq_iff hT.ne').mpr
    dsimp only [C,T,z,r]
    field_simp [sub_ne_zero.mpr hSub.ne']
    ring
  have hCert := FixedCapSubcriticalDeterminant.clearedEntries_pos hz hlo hhi hr hs hw
  let Z := 1+s
  let a := 1+w
  let V := 1+2*s
  let Y := a*V
  let X := c*Z
  let L := Y-X
  let W := (T-C)*a^4
  let Q := 8*T^2-7*C*T+6*C^2
  have hCleared : 0 <
      (W*scaledMeanEntry (C*Z) (T*a*V) s Z-Q*(T*a*V-C*Z)^3*Z^3)*
      (W*scaledGapEntry (C*Z) (T*a*V) s Z-Q*(T*a*V-C*Z)*Z)-
      (W*scaledMixedEntry (C*Z) (T*a*V) s Z)^2 := hCert
  have hY : T*Y = T*a*V := by simp only [Y,mul_assoc]
  have hL : T*L = T*a*V-C*Z := by
    change T*(Y-c*Z) = _
    rw [mul_sub,hY,← mul_assoc,mul_comm T c, (div_eq_iff hT.ne').mp hC]
  have h := subcritical_homogeneity T C s w hT.ne'
  dsimp only at h
  rw [hC] at h
  apply pos_of_mul_pos_right _ (pow_nonneg hT.le 8)
  rw [h]
  change 0 <
      (W*scaledMeanEntry (C*Z) (T*Y) s Z-Q*(T*L)^3*Z^3)*
      (W*scaledGapEntry (C*Z) (T*Y) s Z-Q*(T*L)*Z)-
      (W*scaledMixedEntry (C*Z) (T*Y) s Z)^2
  rwa [hY,hL]

private theorem fixedCap_subcritical_strict {rho c m g : ℝ} {d : ℝ × ℝ}
    (hRho : rho ∈ Ioo (82224/100000 : ℝ) (82225/100000))
    (hRoot : anchorRadialNumerator rho = 0)
    (hUnique : ∀ r, anchorRadialNumerator r = 0 → r = rho)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hSub : c < rho)
    (hm : m ∈ Ioc (0 : ℝ) 1) (hg : 0 < g) (hgm : g < m) (hv : m+g ≤ 1)
    (hd : euclideanSquare d = 1) :
    diagonalCurvature c 1 < lineHessian (normalizeCost 1 0 0 c) (m-g,m+g) d := by
  let x := c*m
  let t := g/m
  let Q := (8-7*c+6*c^2)/(2*(1-c))
  have hx : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hc.1 hm.1, (mul_le_of_le_one_right hc.1.le hm.2).trans_lt hc.2⟩
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hg hm.1, (div_lt_one hm.1).mpr hgm⟩
  have hQ : diagonalCurvature c 1 = Q := by simp [diagonalCurvature,Q]
  have hNonneg : 0 ≤ Q := by
    have hN : 0 ≤ 8-7*c+6*c^2 := by nlinarith [sq_nonneg c, hc.2]
    exact div_nonneg hN (by have := hc.2; positivity)
  have hMin : Q ≤ diagonalCurvature c m := by
    obtain ⟨r,_,hrRoot,_,hOpt,_⟩ := fixed_cap_anchor_radial_threshold.2.1
    have hEq := hUnique r hrRoot
    subst r
    obtain ⟨_,hstrict⟩ := hOpt c hc
    dsimp only at hstrict
    rw [min_eq_left ((one_le_div hc.1).mpr hSub.le)] at hstrict
    by_cases h : m = 1
    · rw [h,hQ]
    · specialize hstrict m hm h
      have hOne := (fixed_cap_anchor_radial_threshold.1 c 1 one_pos (by simpa using hc.2)).1
      have hM := (fixed_cap_anchor_radial_threshold.1 c m hm.1 hx.2).1
      dsimp only at hOne hM
      rw [hOne,hM,hQ] at hstrict
      exact hstrict.le
  have hD0 : (2*Q*m^5)*(1-x) ≤ 6*x^2 - 7*x + 8 := by
    have hPos : 0 < 2*(1-x)*m^5 := by exact mul_pos (mul_pos two_pos (sub_pos.mpr hx.2)) (pow_pos hm.1 5)
    have h := (le_div_iff₀ hPos).mp hMin
    nlinarith only [h]
  have hGap := gapEntry_strict_of_diagonal_bound hx.1 hx.2 ht.1 ht.2
    (mul_nonneg (mul_nonneg two_pos.le hNonneg) (pow_nonneg hm.1.le 5)) hD0
  rw [hQ]
  apply subcritical_hessian_gt c m g d hc.2 hm.1 hg hgm hv hx.2 hd
  · convert hGap using 1 <;> ring
  · intro s w hs hw
    exact subcritical_scaled_det hRho hRoot hc.1 hSub hs hw

/-- The infimum of the fixed-cap anchor curvature over separated depths and unit directions. -/
theorem fixed_cap_anchor_global_infimum :
    let read := fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      lineHessian (normalizeCost 1 0 0 p.1) p.2.1 p.2.2
    ∀ c ∈ Ioo (0 : ℝ) 1,
    ∃ rho ∈ Ioo (82224/100000 : ℝ) (82225/100000),
      anchorRadialNumerator rho = 0 ∧
      let curvatures := {value | ∃ u v : ℝ, ∃ d : ℝ × ℝ,
        0 < u ∧ u < v ∧ v ≤ 1 ∧ euclideanSquare d = 1 ∧ value = read (c, (u,v), d)}
      let q := diagonalCurvature c (min 1 (rho/c))
      IsGLB curvatures q ∧ q ∉ curvatures := by
  intro read c hc
  obtain ⟨rho,hRho,hRoot,hUnique,hOpt,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  refine ⟨rho,hRho,hRoot,?_⟩
  intro curvatures q
  have hStrict : ∀ value ∈ curvatures, q < value := by
    rintro value ⟨u,v,d,hu,huv,hv,hd,rfl⟩
    let m := (u+v)/2
    let g := (v-u)/2
    have hm : m ∈ Ioc (0 : ℝ) 1 := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hg : 0 < g := by dsimp [g]; linarith
    have hgm : g < m := by dsimp [g,m]; linarith
    have hV : m+g ≤ 1 := by dsimp [g,m]; linarith
    have hPair : (m-g,m+g) = (u,v) := by apply Prod.ext <;> dsimp [m,g] <;> ring
    change q < lineHessian (normalizeCost 1 0 0 c) (u,v) d
    rw [← hPair]
    by_cases hSuper : rho ≤ c
    · dsimp only [q]
      rw [min_eq_right ((div_le_one hc.1).mpr hSuper)]
      exact fixedCap_supercritical_strict hRho hRoot hUnique hc hSuper hm hg hgm hd
    · dsimp only [q]
      rw [min_eq_left ((one_le_div hc.1).mpr (le_of_not_ge hSuper))]
      exact fixedCap_subcritical_strict hRho hRoot hUnique hc (lt_of_not_ge hSuper) hm hg hgm hV hd
  refine ⟨⟨fun v hv => (hStrict v hv).le, ?_⟩, fun hv => (hStrict q hv).false⟩
  intro bound hBound
  by_contra! hb
  have hm := (hOpt c hc).1
  obtain ⟨u,v,hu,huv,hv,hBelow⟩ := separated_approximation hc hm hb
  exact (not_lt_of_ge (hBound ⟨u,v,_,hu,huv,hv,anti_diagonal_unit,rfl⟩)) hBelow

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
