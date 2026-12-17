/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CubicDepthInfima
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CubicDepthInfima
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Common absolute cubic correction for the depth infima at the radial threshold. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain

/-! The common cubic correction for the two depth infima. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CubicDepthInfima

open Filter Set Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
  (outerResidue outer_split residues_at_collision gap_domain_open residues_smooth capped_mem_gap_domain
   gap_hessian_has_regularization)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
  (regularizedHessian)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (gapDirection half_sqrt_two_sq)

open FixedCapWeakGap FixedCapAnchorRadial AllPathWeakGap
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
  (antiDirection anchor_trial_exact critical_radial_decomposition critical_radial_quadratic_coefficient)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (recovery_basis_quadratic meanDirection gap_direction_unit)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
  (gapCoefficient gap_coefficient_at_zero U)

private theorem moving_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ → E} {v : E} (hr : Tendsto r (𝓝[>] 0) (𝓝 v)) (a : E) :
    HasDerivWithinAt (fun t : ℝ => a + t • r t) v (Ioi 0) 0 := by
  apply (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi 0) (by simp)).mpr
  apply hr.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  have ht' : t ≠ 0 := ne_of_gt ht
  simp [slope_def_module, ht']

private theorem first_correction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ → E} {F : E → ℝ} {v : E}
    (hx : HasDerivWithinAt x v (Ioi 0) 0) (hF : DifferentiableAt ℝ F (x 0)) :
    Tendsto (fun t => (F (x t) - F (x 0)) / t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ F (x 0) v)) := by
  have h := HasFDerivAt.comp_hasDerivWithinAt 0 hF.hasFDerivAt hx
  simpa only [slope_fun_def_field,sub_zero,Function.comp_apply] using
    (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi 0) (by simp)).mp h

/-- The exact anchor gap coefficient in the squared half-gap coordinate. -/
noncomputable def gapSquareCoefficient (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  let x := c * p.1
  let s := p.2 / p.1 ^ 2
  let q := 6 * x^2 - 7 * x + 8
  (60*x^2 - 66*x + 72 + (6*x^2 - 3*x - 6*q)*s + 4*q*s^2 - q*s^3) /
    (2*p.1^7*(1-x)*(1-s)^4)

/-- Recover the anchor gap coefficient by substituting the squared half-gap. -/
theorem gap_square_coefficient_eq (c m g : ℝ) :
    gapSquareCoefficient c (m, g^2) = gapCoefficient c m g := by
  unfold gapSquareCoefficient gapCoefficient
  dsimp only
  rw [← div_pow]
  congr 1
  ring

private theorem gap_correction {c k : ℝ} (hc : c ∈ Ioo 0 1)
    {q r : ℝ → ℝ} {z : ℝ}
    (hq : Tendsto q (𝓝[>] 0) (𝓝 k)) (hr : Tendsto r (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun t => (gapCoefficient c (1-t*q t) (t*r t) - anchorScaleCoefficient c 1) / t)
      (𝓝[>] 0) (𝓝 (-k * deriv (anchorScaleCoefficient c) 1)) := by
  let F := gapSquareCoefficient c
  let p (t : ℝ) : ℝ × ℝ := (1 - t * q t, (t * r t)^2)
  let a : ℝ × ℝ := (1,0)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hv : Tendsto (fun t => (-q t, t * r t^2)) (𝓝[>] 0) (𝓝 (-k,0)) := by
    simpa only [zero_mul] using hq.neg.prodMk_nhds (ht.mul (hr.pow 2))
  have hp : HasDerivWithinAt p (-k,0) (Ioi 0) 0 := by
    convert moving_derivative hv a using 1
    funext t
    apply Prod.ext <;> dsimp [p,a] <;> ring
  have hF : DifferentiableAt ℝ F a := by
    unfold F gapSquareCoefficient
    have hc' : 1 - c ≠ 0 := (sub_pos.mpr hc.2).ne'
    fun_prop (disch := norm_num [a, hc'])
  have hp₀ : p 0 = a := by simp [p,a]
  have hCorr := first_correction hp (hp₀ ▸ hF)
  rw [hp₀] at hCorr
  have hLine : HasDerivAt (fun m : ℝ => (m, (0 : ℝ))) (1,0) 1 :=
    (hasDerivAt_id 1).prodMk (hasDerivAt_const 1 0)
  have hD := HasFDerivAt.comp_hasDerivAt 1 hF.hasFDerivAt hLine
  have hEq : (fun m : ℝ => F (m,0)) =ᶠ[𝓝 1] anchorScaleCoefficient c := by
    have hM : ∀ᶠ m : ℝ in 𝓝 1, 0 < m :=
      Ioi_mem_nhds zero_lt_one
    have hC : ∀ᶠ m : ℝ in 𝓝 1, c*m < 1 :=
      (show ContinuousAt (fun m : ℝ => c*m) 1 by fun_prop).eventually
        (Iio_mem_nhds (by simpa using hc.2))
    filter_upwards [hM,hC] with m hm hcm
    change gapSquareCoefficient c (m,0) = _
    rw [← zero_pow (by decide : (2 : ℕ) ≠ 0),gap_square_coefficient_eq]
    exact gap_coefficient_at_zero hm hcm
  have hd : fderiv ℝ F a (1,0) = deriv (anchorScaleCoefficient c) 1 :=
    ((hD.congr_of_eventuallyEq hEq.symm).deriv).symm
  have hVec : ((-k,0) : ℝ × ℝ) = (-k) • ((1,0) : ℝ × ℝ) := by
    apply Prod.ext <;> simp
  rw [hVec, map_smul, smul_eq_mul, hd] at hCorr
  have hValue : F a = anchorScaleCoefficient c 1 := by
    change gapSquareCoefficient c (1,0) = _
    rw [← zero_pow (by decide : (2 : ℕ) ≠ 0),gap_square_coefficient_eq]
    exact gap_coefficient_at_zero zero_lt_one (by simpa using hc.2)
  simpa only [hValue, p, F, gap_square_coefficient_eq] using hCorr

private theorem radial_correction {c k : ℝ} (hc : c ∈ Ioo 0 1)
    {q : ℝ → ℝ} (hq : Tendsto q (𝓝[>] 0) (𝓝 k)) :
    Tendsto (fun t => (radialCoefficient c c (1-t*q t) - radialCoefficient c c 1) / t)
      (𝓝[>] 0) (𝓝 (-k * deriv (radialCoefficient c c) 1)) := by
  let f := radialCoefficient c c
  let m (t : ℝ) := 1 - t * q t
  have hm : HasDerivWithinAt m (-k) (Ioi 0) 0 := by
    simpa [m,sub_eq_add_neg] using moving_derivative hq.neg (1 : ℝ)
  have hf : DifferentiableAt ℝ f 1 := by
    unfold f radialCoefficient
    unfold U
    fun_prop (disch := simp [sub_ne_zero.mpr (ne_of_gt hc.2), hc.1.ne'])
  have hx : m 0 = 1 := by simp [m]
  have hAt : HasDerivAt f (deriv f 1) (m 0) := hx.symm ▸ hf.hasDerivAt
  have hd := hAt.comp_hasDerivWithinAt 0 hm
  simpa only [slope_fun_def_field,sub_zero,Function.comp_apply,hx,m,f,mul_comm] using
    (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi 0) (by simp)).mp hd

private theorem moving_pole_cancellation (R : ℝ × ℝ → ℝ) (hR : ContDiffAt ℝ 2 R (1, 1))
    {r q : ℝ → ℝ} {z k : ℝ} (hr : Tendsto r (𝓝[>] 0) (𝓝 z))
    (hq : Tendsto q (𝓝[>] 0) (𝓝 k)) :
    let x (t : ℝ) := (1-t*q t-t*r t,1-t*q t+t*r t)
    Tendsto (fun t : ℝ => (regularizedHessian R (x t) gapDirection-R (1,1)/2)/t)
      (𝓝[>] 0) (𝓝 (-k*(fderiv ℝ R (1,1) (1,1))/2)) := by
  intro x
  let u : ℝ × ℝ := (1,1)
  let w : ℝ × ℝ := (-1,1)
  let d := gapDirection
  let s := Real.sqrt 2/2
  have hs : s^2 = 1/2 := half_sqrt_two_sq
  have hd : d = s • w := by
    apply Prod.ext <;> simp [d,gapDirection,s,w]
  have hHalf : halfGap d = s := by
    change (s - (-s))/2 = s
    ring
  have hx0 : x 0 = u := by simp [x,u]
  have htPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hPath : HasDerivWithinAt x ((-k) • u + z • w) (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi 0) (by simp)).mpr
    have hLim := (hq.neg.sub hr).prodMk_nhds (hq.neg.add hr)
    have hLim' : Tendsto (fun t => (-q t-r t,-q t+r t)) (𝓝[>] 0)
        (𝓝 ((-k) • u + z • w)) := by
      change Tendsto (fun t => (-q t-r t,-q t+r t)) (𝓝[>] 0) (𝓝 (-k*1+z*(-1),-k*1+z*1))
      simpa only [mul_one,mul_neg,← sub_eq_add_neg] using hLim
    apply hLim'.congr'
    filter_upwards [htPos] with t ht
    rw [slope_def_module,hx0,sub_zero]
    apply Prod.ext <;> dsimp [x,u] <;> field_simp [ht.ne'] <;> ring
  have hBase : HasFDerivAt R (fderiv ℝ R (1,1)) (x 0) := by
    rw [hx0]
    exact (hR.differentiableAt (by norm_num)).hasFDerivAt
  have hRatio : Tendsto (fun t => (R (x t)-R (1,1))/t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ R (1,1) ((-k) • u + z • w))) := by
    have hJ := HasFDerivAt.comp_hasDerivWithinAt 0 hBase hPath
    have hSlope := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi 0) (by simp)).mp hJ
    simpa only [slope_fun_def_field,hx0,sub_zero,Function.comp_apply] using hSlope
  have hX : Tendsto x (𝓝[>] 0) (𝓝 (1,1)) := by
    rw [show (1,1) = x 0 from hx0.symm]
    exact hPath.continuousWithinAt
  have hF : Tendsto (fun t => fderiv ℝ R (x t) d) (𝓝[>] 0)
      (𝓝 (fderiv ℝ R (1,1) d)) :=
    ((hR.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).tendsto.comp hX
  have hFF : Tendsto (fun t => iteratedFDeriv ℝ 2 R (x t) (fun _ => d)) (𝓝[>] 0)
      (𝓝 (iteratedFDeriv ℝ 2 R (1,1) (fun _ => d))) :=
    ((hR.continuousAt_iteratedFDeriv (k := 2) le_rfl).eval continuousAt_const).tendsto.comp hX
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := (((hT.mul (hr.pow 2)).div_const (2:ℝ)).mul hFF).sub
    ((hr.mul (tendsto_const_nhds (x := s))).mul hF)
  have hh := hh.add ((tendsto_const_nhds (x := (1/2:ℝ))).mul hRatio)
  have hRHS : ((0:ℝ)*z^2/2)*iteratedFDeriv ℝ 2 R (1,1) (fun _ => d) -
      z*s*fderiv ℝ R (1,1) d + (1/2)*fderiv ℝ R (1,1) ((-k) • u+z • w) =
        -k*(fderiv ℝ R (1,1) (1,1))/2 := by
    rw [hd,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    change _ = -k*(fderiv ℝ R (1,1) u)/2
    linear_combination (-z*fderiv ℝ R (1,1) w)*hs
  rw [hRHS] at hh
  apply hh.congr'
  filter_upwards [htPos] with t ht
  have hGap : halfGap (x t) = t*r t := by unfold halfGap x; ring
  change ((t*r t^2)/2)*iteratedFDeriv ℝ 2 R (x t) (fun _ => d)
      - r t*s*fderiv ℝ R (x t) d + (1/2)*((R (x t)-R (1,1))/t) =
    (regularizedHessian R (x t) d-R (1,1)/2)/t
  unfold regularizedHessian
  rw [hGap,hHalf,hs]
  field_simp [ht.ne']
  ring

private theorem outer_correction {c z k : ℝ} (hc : c ∈ Ioo 0 1) (hz : 0 < z)
    {r q : ℝ → ℝ} (hr : Tendsto r (𝓝[>] 0) (𝓝 z))
    (hq : Tendsto q (𝓝[>] 0) (𝓝 k)) :
    let x (t : ℝ) := (1-t*q t-t*r t,1-t*q t+t*r t)
    (∀ᶠ t in 𝓝[>] 0, x t ∈ depthTriangle 1) →
    Tendsto (fun t => (t^5 * lineHessian (normalizeCost 0 0 1 c) (x t) gapDirection -
      t^2 * (leadingGap c 1 / (r t)^3)) / t^3)
      (𝓝[>] 0) (𝓝 (-k * deriv (leadingGap c) 1 / z^3)) := by
  intro x hFeas
  let R := outerResidue c
  let b := leadingGap c
  have hAt : ContDiffAt ℝ 2 R (1,1) :=
    (residues_smooth c).2.contDiffAt
      ((gap_domain_open c).mem_nhds (capped_mem_gap_domain hc zero_lt_one le_rfl le_rfl))
  have hNear : ∀ᶠ m : ℝ in 𝓝 1, R (m,m)/2 = b m := by
    have hC : ∀ᶠ m : ℝ in 𝓝 1, c*m < 1 :=
      (show ContinuousAt (fun m : ℝ => c*m) 1 by fun_prop).eventually
        (Iio_mem_nhds (by simpa using hc.2))
    filter_upwards [Ioi_mem_nhds zero_lt_one, hC] with m hm hcm
    exact (residues_at_collision hm hcm).2
  have hEq : (fun m : ℝ => R (m,m)/2) =ᶠ[𝓝 1] b := hNear
  have hLine : HasDerivAt (fun m : ℝ => (m,m)) (1,1) 1 :=
    (hasDerivAt_id 1).prodMk (hasDerivAt_id 1)
  have hF : HasFDerivAt R (fderiv ℝ R (1,1)) ((fun m : ℝ => (m,m)) 1) :=
    (hAt.differentiableAt (by norm_num)).hasFDerivAt
  have hb := (hF.comp_hasDerivAt (f := fun m : ℝ => (m,m)) 1 hLine).div_const 2
  have hb' : fderiv ℝ R (1,1) (1,1) / 2 = deriv b 1 :=
    (hb.congr_of_eventuallyEq hEq.symm).deriv.symm
  have hBase : R (1,1)/2 = b 1 := hEq.eq_of_nhds
  have hCorr := moving_pole_cancellation R hAt hr hq
  have hCoef : -k * (fderiv ℝ R (1,1) (1,1)) / 2 = -k * deriv b 1 := by
    rw [← hb']
    ring
  change Tendsto (fun t => (regularizedHessian R (x t) gapDirection - R (1,1)/2)/t)
    (𝓝[>] 0) (𝓝 (-k * (fderiv ℝ R (1,1) (1,1)) / 2)) at hCorr
  rw [hBase,hCoef] at hCorr
  apply (hCorr.div (hr.pow 3) (pow_ne_zero 3 hz.ne')).congr'
  filter_upwards [hFeas, self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
    hr.eventually (Ioi_mem_nhds hz)] with t htF ht hrPos
  have hg : halfGap (x t) = t*r t := by unfold halfGap x; ring
  have hR := gap_hessian_has_regularization (gap_domain_open c) (residues_smooth c).2
    (capped_mem_gap_domain hc htF.1 htF.2.1.le htF.2.2)
    (show halfGap (x t) ≠ 0 by rw [hg]; exact mul_ne_zero (ne_of_gt (show 0 < t from ht)) hrPos.ne')
    (d := gapDirection)
  rw [← show normalizeCost 0 0 1 c = fun p => R p/(p.2-p.1) from funext (outer_split c), hg] at hR
  change ( (regularizedHessian R (x t) gapDirection - b 1) / t) / (r t)^3 = _
  rw [← hR]
  field_simp [ne_of_gt (show 0 < t from ht), hrPos.ne']
  ring

/-- Cubic correction along feasible depth paths localized at a common positive ratio. -/
theorem cubic_along_depth_path :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {c z : ℝ} (hRoot : anchorRadialNumerator c = 0) (hz : 0 < z)
    {r q : ℝ → ℝ} (hr : Tendsto r (𝓝[>] 0) (𝓝 z)) (hq : Tendsto q (𝓝[>] 0) (𝓝 z)),
    let x (t : ℝ) := (1-t*q t-t*r t,1-t*q t+t*r t)
    let F (t : ℝ) := anchorScaleCoefficient c 1 * (r t)^2
      + radialCoefficient c c 1 * (q t)^2 + leadingGap c 1 / (r t)^3
    (∀ᶠ t in 𝓝[>] 0, x t ∈ depthTriangle 1) →
    Tendsto (fun t => (readH (c, t^5, x t, gapDirection) -
      diagonalCurvature c 1 - t^2 * F t) / t^3) (𝓝[>] 0)
      (𝓝 (-z^3 * (deriv (anchorScaleCoefficient c) 1 + deriv (radialCoefficient c c) 1)
        - deriv (leadingGap c) 1 / z^2)) := by
  intro readH c z hRoot hz r q hr hq x F hFeas
  obtain ⟨_, hInterval, _, hUnique, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hc : c ∈ Ioo 0 1 := hUnique c hRoot ▸
    ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1, hInterval.2.trans (by norm_num)⟩
  dsimp only [readH]
  have hG := (hr.pow 2).mul (gap_correction hc hq hr)
  have hD := (hq.pow 2).mul (radial_correction hc hq)
  have hPole := outer_correction hc hz hr hq hFeas
  have h := (hG.add hD).add hPole
  have hCoef : z^2 * (-z*deriv (anchorScaleCoefficient c) 1) +
      z^2 * (-z*deriv (radialCoefficient c c) 1) + -z * deriv (leadingGap c) 1/z^3 =
      -z^3*(deriv (anchorScaleCoefficient c) 1 + deriv (radialCoefficient c c) 1) -
        deriv (leadingGap c) 1/z^2 := by
    field_simp [hz.ne']
    ring
  change Tendsto _ _ (𝓝 (z^2 * (-z*deriv (anchorScaleCoefficient c) 1) +
      z^2 * (-z*deriv (radialCoefficient c c) 1) + -z * deriv (leadingGap c) 1/z^3)) at h
  rw [hCoef] at h
  apply h.congr'
  filter_upwards [hFeas, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t hx ht
  have ht' : t ≠ 0 := ne_of_gt (show 0 < t from ht)
  let m := 1-t*q t
  let g := t*r t
  have hPos : 0 < m := by
    have hLower : 0 < m-g := hx.1
    have hLt : m-g < m+g := hx.2.1
    linarith
  have hGPos : 0 < g := by
    have hLt : m-g < m+g := hx.2.1
    linarith
  have hMLe : m ≤ 1 := by
    have hLe : m+g ≤ 1 := hx.2.2
    linarith
  have hC : c*m < 1 := (mul_le_of_le_one_right hc.1.le hMLe).trans_lt hc.2
  have hAbs : |g| < m := by
    rw [abs_of_pos hGPos]
    exact sub_pos.mp hx.1
  have hRad := critical_radial_decomposition hc.1 zero_lt_one hPos
    (by simpa using hc.2) hC (by simpa using hRoot)
  rw [mul_one] at hRad
  have hAnchor := anchor_trial_exact (c := c) hPos hC hAbs
  have hFlip : lineHessian (normalizeCost 1 0 0 c) (x t) antiDirection =
      lineHessian (normalizeCost 1 0 0 c) (x t) gapDirection := by
    have hh := recovery_basis_quadratic (w := 0) ⟨hc.1.le,hc.2.le⟩ hx 0 (-1)
    have hVec : (0 : ℝ) • meanDirection + (-1 : ℝ) • gapDirection = antiDirection := by
      apply Prod.ext <;> simp [gapDirection,antiDirection]
    rw [hVec] at hh
    norm_num at hh
    exact hh
  change lineHessian (normalizeCost 1 0 0 c) (x t) antiDirection = _ at hAnchor
  rw [hFlip] at hAnchor
  have hTotal := hessian_add_weights (α := 1) (β := 0) (γ := t^5)
    ⟨hc.1,hc.2.le⟩ (p := (x t,gapDirection)) ⟨hx,gap_direction_unit⟩
  simp only [zero_mul,add_zero] at hTotal
  change (r t)^2 * ((gapCoefficient c m g - anchorScaleCoefficient c 1)/t) +
      (q t)^2 * ((radialCoefficient c c m - radialCoefficient c c 1)/t) +
      (t^5 * lineHessian (normalizeCost 0 0 1 c) (x t) gapDirection -
        t^2 * (leadingGap c 1/(r t)^3))/t^3 = _
  rw [hTotal,hAnchor]
  have hRadEq : diagonalCurvature c m =
      diagonalCurvature c 1 + (m-1)^2 * radialCoefficient c c m := by linarith only [hRad]
  rw [hRadEq]
  dsimp only [F,m,g]
  field_simp [ht']
  ring

open ProfileHalfGap FiniteScaleWeakGapLocalization
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain
  (directional_approximation near_minimizer_ratios)

/-- Both depth infima have the same absolute cubic correction at the radial threshold. -/
theorem cubic_depth_infima :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let b := leadingGap rho 1
    let F := centeredProfile A b D 0
    let P := sInf (F '' Ioi 0)
    let H (t : ℝ) (x d : ℝ × ℝ) := readH (rho, t^5, x, d)
    let I (t : ℝ) := sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => H t p.1 p.2) '' cappedUnitDirections)
    let IAnti (t : ℝ) := sInf ((fun x => H t x (-(Real.sqrt 2/2),Real.sqrt 2/2)) '' depthTriangle 1)
    ∃ z > 0, F z = P ∧
      let L := -z^3 * (deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
        - deriv (leadingGap rho) 1 / z^2
      Tendsto (fun t => (IAnti t - diagonalCurvature rho 1 - t^2 * P)/t^3) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun t => (I t - diagonalCurvature rho 1 - t^2 * P)/t^3) (𝓝[>] 0) (𝓝 L) := by
  intro readH rho hRoot A D b F P H I IAnti
  obtain ⟨_, hInterval, _, hUnique, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hrho : rho ∈ Ioo 0 1 := hUnique rho hRoot ▸
    ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1,hInterval.2.trans (by norm_num)⟩
  let A₀ := (30*rho^2-33*rho+36)/(1-rho)
  let D₀ := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
  have hA : A = A₀ := by simp [A,A₀,anchorScaleCoefficient]
  have hD : D = D₀ := by
    obtain ⟨_, hLimit⟩ := critical_radial_quadratic_coefficient (m := 1) hrho.1 zero_lt_one
      (by simpa using hrho.2) (by simpa using hRoot)
    have hCont : ContinuousAt (radialCoefficient rho rho) 1 := by
      have hPos : 0 < 1-rho := sub_pos.mpr hrho.2
      unfold radialCoefficient U
      fun_prop (disch := simp [hPos.ne',hrho.1.ne'])
    exact tendsto_nhds_unique hCont.tendsto (by simpa only [mul_one,one_pow] using hLimit)
  have hD₀ : 0 ≤ D := by
    rw [hD]
    have hn : 0 < 76-106*rho+72*rho^2 := by nlinarith only [sq_nonneg (rho-53/72)]
    exact div_nonneg (mul_nonneg hrho.1.le hn.le) (by positivity)
  obtain ⟨y, hy, C, hC, eta, hEta, hLoc⟩ := (finite_scale_weak_gap_localization hRoot).2
  let z := y 0
  have hz : 0 < z := (hy 0).1
  have hP : 0 < P := by
    simpa only [P,F,hA,hD,b,A₀,D₀] using (hy 0).2.1
  have hzMin : F z = P := by
    simpa only [P,F,hA,hD,b,A₀,D₀,z] using (hy 0).2.2
  refine ⟨z,hz,hzMin,?_⟩
  let L := -z^3 * (deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
    - deriv (leadingGap rho) 1 / z^2
  let err (t v : ℝ) := (v - diagonalCurvature rho 1 - t^2 * P)/t^3
  change Tendsto (fun t => err t (IAnti t)) _ (𝓝 L) ∧ Tendsto (fun t => err t (I t)) _ (𝓝 L)
  obtain ⟨hJointBdd, hAntiBdd, x, _, hApprox⟩ := directional_approximation hrho hRoot
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨_,_,_,_,_,hRel⟩ := GlobalDirectionGain.global_directional_gain hRoot
  have hRelative : Tendsto (fun t => (IAnti t - I t)/t^4) (𝓝[>] 0) _ := hRel
  have hSmall (n : ℕ) (hn : n ≠ 0) : Tendsto
      (fun t => (IAnti t-I t)/t^4 * t^n) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow hn] using hRelative.mul (hT.pow n)
  let p t := (x t,gapDirection)
  have hp : ∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections :=
    hPos.mono fun t ht => ⟨(hApprox t ht).1, gap_direction_unit⟩
  let delta t := t + (H t (x t) gapDirection - I t)/(t^2 * P)
  have hDelta : Tendsto delta (𝓝[>] 0) (𝓝 0) := by
    have hZero : Tendsto (fun t => t + ((IAnti t-I t)/t^4*t^2+t^3)/P) (𝓝[>] 0) (𝓝 0) := by
      simpa using hT.add (((hSmall 2 (by decide)).add (hT.pow 3)).div_const P)
    apply squeeze_zero' _ _ hZero
    · filter_upwards [hPos,hp] with t ht hpt
      have hLe : I t ≤ H t (x t) gapDirection := csInf_le (hJointBdd t ht) ⟨p t,hpt,rfl⟩
      exact add_nonneg ht.le (div_nonneg (sub_nonneg.mpr hLe) (by positivity))
    · filter_upwards [hPos] with t ht
      have hApp : H t (x t) gapDirection < IAnti t + t^5 := (hApprox t ht).2.2.1
      have hDen : 0 < t^2 * P := by positivity
      have hEq : ((IAnti t-I t)/t^4*t^2+t^3)/P =
          (IAnti t+t^5-I t)/(t^2*P) := by field_simp [ht.ne',hP.ne']; ring
      rw [hEq]
      have hNum : H t (x t) gapDirection - I t ≤ IAnti t + t^5 - I t :=
        sub_le_sub_right hApp.le _
      exact add_le_add_right (div_le_div_of_nonneg_right hNum hDen.le) t
  have hLocal (t : ℝ) (ht : 0 < t) (sample : (ℝ × ℝ) × (ℝ × ℝ))
      (hs : sample ∈ cappedUnitDirections) :
      t + (H t sample.1 sample.2-I t)/(t^2*P) < eta →
        |(sample.1.2-sample.1.1)/2/(t*z)-1| + |(sample.1.1+sample.1.2)/2-(1-t*z)|/(t*z)
          ≤ C * Real.sqrt (t + (H t sample.1 sample.2-I t)/(t^2*P)) := by
    have h := hLoc hrho ht (show (0:ℝ) ∈ Icc 0 1 by norm_num) sample hs
    simp only [div_self hrho.1.ne', sub_self, zero_div, abs_zero, zero_add,
      max_eq_right (hy 0).1.le, mul_zero, sub_zero, mul_one] at h
    simpa only [P,F,hA,hD,b,A₀,D₀,z,H,I] using (fun hn => (h hn).1)
  have hRatios := near_minimizer_ratios hz hEta hp hLocal hDelta
  let r t := ((x t).2-(x t).1)/2/t
  let q t := (1-((x t).1+(x t).2)/2)/t
  let depths (t : ℝ) := (1-t*q t-t*r t,1-t*q t+t*r t)
  have hDepths : depths =ᶠ[𝓝[>] 0] x := by
    filter_upwards [hPos] with t ht
    apply Prod.ext <;> dsimp [depths,q,r] <;> field_simp [ht.ne'] <;> ring
  have hFeas : ∀ᶠ t in 𝓝[>] 0, depths t ∈ depthTriangle 1 := by
    filter_upwards [hPos,hDepths] with t ht hx
    rw [hx]
    exact (hApprox t ht).1
  let W (t : ℝ) := A * (r t)^2 + D * (q t)^2 + b/(r t)^3
  have hPath := cubic_along_depth_path hRoot hz hRatios.1 hRatios.2 hFeas
  have hNear :
      Tendsto (fun t => (H t (x t) gapDirection - diagonalCurvature rho 1 - t^2 * W t)/t^3)
        (𝓝[>] 0) (𝓝 L) := by
    apply hPath.congr'
    filter_upwards [hDepths] with t hx
    change (H t (depths t) gapDirection - diagonalCurvature rho 1 - t^2 * W t)/t^3 = _
    rw [hx]
  let trial (t : ℝ) := (1-t*z-t*z,1-t*z+t*z)
  have hTrialFeas : ∀ᶠ t in 𝓝[>] 0, trial t ∈ depthTriangle 1 := by
    have hUpper : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/(2*z) :=
      hT.eventually (Iio_mem_nhds (by positivity))
    filter_upwards [hUpper,hPos] with t htBound ht
    have hBound := (lt_div_iff₀ (by positivity : 0 < 2*z)).mp htBound
    have htz := mul_pos ht hz
    refine ⟨?_,?_,?_⟩ <;> dsimp [trial] <;> nlinarith only [hBound,htz]
  have hF0 (u : ℝ) (hu : 0 ≤ u) : F u = A*u^2+D*u^2+b/u^3 := by
    simp only [F,centeredProfile,sub_zero,neg_zero,max_eq_right hu,max_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
    ring
  have hTrial : Tendsto (fun t => err t (H t (trial t) gapDirection)) (𝓝[>] 0) (𝓝 L) := by
    have h := cubic_along_depth_path hRoot hz tendsto_const_nhds tendsto_const_nhds hTrialFeas
    change Tendsto (fun t => (H t (trial t) gapDirection - diagonalCurvature rho 1 -
      t^2 * (A*z^2+D*z^2+b/z^3))/t^3) (𝓝[>] 0) (𝓝 L) at h
    rw [← hF0 z hz.le, hzMin] at h
    exact h
  have hModel : ∀ᶠ t in 𝓝[>] 0, P ≤ W t := by
    filter_upwards [hFeas,hPos] with t hx ht
    have hrPos : 0 < r t := by
      have hLt : 1-t*q t-t*r t < 1-t*q t+t*r t := hx.2.1
      exact pos_of_mul_pos_right (by linarith only [hLt]) ht.le
    have hqr : r t ≤ q t := by
      have hbnd : 1-t*q t+t*r t ≤ 1 := hx.2.2
      exact le_of_mul_le_mul_left (by linarith only [hbnd] : t*r t ≤ t*q t) ht
    have hBdd : BddBelow (F '' Ioi 0) := by
      refine ⟨0,?_⟩
      rintro _ ⟨u,hu,rfl⟩
      rw [hF0 u hu.le]
      have hApos : 0 < A := anchorScaleCoefficient_pos zero_lt_one (by simpa using hrho.2)
      have hbpos : 0 < b := leadingGap_pos zero_lt_one (by simpa using hrho.2)
      exact add_nonneg (add_nonneg (mul_nonneg hApos.le (sq_nonneg _))
        (mul_nonneg hD₀ (sq_nonneg _))) (div_nonneg hbpos.le (pow_nonneg hu.le _))
    have hMin : P ≤ F (r t) := csInf_le hBdd ⟨r t,hrPos,rfl⟩
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrPos.le hqr 2) hD₀
    rw [hF0 _ hrPos.le] at hMin
    dsimp [W]
    linarith only [hMin,hsq]
  have hLowLimit := hNear.sub (hT.pow 2)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] at hLowLimit
  have hAnti : Tendsto (fun t => err t (IAnti t)) (𝓝[>] 0) (𝓝 L) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowLimit hTrial
    · filter_upwards [hPos,hModel] with t ht hW
      have hApp : H t (x t) gapDirection < IAnti t+t^5 := (hApprox t ht).2.2.1
      have hDen : 0 < t^3 := pow_pos ht _
      have hW' := mul_le_mul_of_nonneg_left hW (sq_nonneg t)
      change (_ - _ - t^2*W t)/t^3 - t^2 ≤ (_ - _ - t^2*P)/t^3
      rw [sub_le_iff_le_add]
      have hEq : (IAnti t-diagonalCurvature rho 1-t^2*P)/t^3+t^2 =
          (IAnti t-diagonalCurvature rho 1-t^2*P+t^5)/t^3 := by field_simp [ht.ne']
      rw [hEq]
      exact div_le_div_of_nonneg_right (by linarith only [hApp,hW']) hDen.le
    · filter_upwards [hPos,hTrialFeas] with t ht hx
      have hLe : IAnti t ≤ H t (trial t) gapDirection := csInf_le (hAntiBdd t ht) ⟨trial t,hx,rfl⟩
      exact div_le_div_of_nonneg_right (sub_le_sub_right (sub_le_sub_right hLe _) _) (pow_nonneg ht.le _)
  refine ⟨hAnti,?_⟩
  have hEnd := hAnti.sub (hSmall 1 (by decide))
  rw [sub_zero] at hEnd
  apply hEnd.congr'
  filter_upwards [hPos] with t ht
  dsimp only [err]
  field_simp [ht.ne']
  ring

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CubicDepthInfima
