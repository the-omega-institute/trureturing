/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/JointDepthDirection
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/JointDepthDirection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Joint depth and direction attainment and the displacement from the restricted optimum. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RestrictedDepthAttainment
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction

/-! Joint depth and unit-direction minimization at the radial threshold. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDepthDirection

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapWeakGap WeightedCappedLimit QuarticDepthInfima
open FixedCapAnchorRadial SignedDirectionGain
open JointDirectionReduction
open private jointScaledMixed_smooth_zero jointSeparation_smooth_pos smooth_scaledGain anchorSeparation_zero_eq outerScaledDiagonal_exact from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction
  (outerScaledDiagonal)
open private positive_collision_separation from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain

noncomputable section

private theorem zero_derivative_of_quadratic_scale {E : ℝ × ℝ × ℝ → ℝ} {r q : ℝ}
    (hE : DifferentiableAt ℝ E (0, r, q)) :
    fderiv ℝ (fun p => p.1 ^ 2 * E p) (0, r, q) = 0 := by
  have hFst : HasFDerivAt (@Prod.fst ℝ (ℝ × ℝ))
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (0, r, q) := hasFDerivAt_fst
  have hPow := hFst.pow 2
  have hProd := hPow.mul hE.hasFDerivAt
  have hDeriv : HasFDerivAt ((fun p : ℝ × ℝ × ℝ => p.1 ^ 2) * E)
      (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (0, r, q) := by
    simpa using hProd
  change fderiv ℝ ((fun p : ℝ × ℝ × ℝ => p.1 ^ 2) * E) (0, r, q) = 0
  exact hDeriv.fderiv

private theorem reduced_deficit_derivative {F E : ℝ × ℝ × ℝ → ℝ} {z : ℝ}
    (hF : DifferentiableAt ℝ F (0, z, z)) (hE : DifferentiableAt ℝ E (0, z, z)) :
    fderiv ℝ (fun p => F p - p.1 ^ 2 * E p) (0, z, z) (0, 0, 1) =
      fderiv ℝ F (0, z, z) (0, 0, 1) := by
  have hFst : DifferentiableAt ℝ (@Prod.fst ℝ (ℝ × ℝ)) (0, z, z) := by fun_prop
  have hCorrection : DifferentiableAt ℝ (fun p => p.1 ^ 2 * E p) (0, z, z) :=
    (hFst.pow 2).mul hE
  change fderiv ℝ (F - (fun p => p.1 ^ 2 * E p)) (0, z, z) (0, 0, 1) = _
  rw [fderiv_sub hF hCorrection, zero_derivative_of_quadratic_scale hE, sub_zero]

private theorem radialD_corrected_eventually {S E : ℝ × ℝ → ℝ} {z : ℝ}
    (hS : ContDiffAt ℝ 3 S (0, z)) (hE : ContDiffAt ℝ 3 E (0, z)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, z),
      gapDerivative (fun v => S v - v.1 ^ 2 * E v) p = gapDerivative S p - p.1 ^ 2 * gapDerivative E p := by
  have hS' := hS.eventually (by norm_num)
  have hE' := hE.eventually (by norm_num)
  filter_upwards [hS', hE'] with p hpS hpE
  have hSd := hpS.differentiableAt (by norm_num)
  have hEd := hpE.differentiableAt (by norm_num)
  have hpFst : HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  let T : ℝ × ℝ → ℝ := fun v => v.1 ^ 2
  have hT : HasFDerivAt T ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa [T, pow_one] using hpFst.pow 2
  have hCorr := (hT.mul hEd.hasFDerivAt).fderiv
  unfold gapDerivative
  change fderiv ℝ (S - T * E) p (0, 1) = _
  rw [fderiv_sub hSd (hT.differentiableAt.mul hEd), hCorr]
  simp [T]

private theorem radialD_jet_unchanged {S E : ℝ × ℝ → ℝ} {z : ℝ}
    (hS : ContDiffAt ℝ 3 S (0, z)) (hE : ContDiffAt ℝ 3 E (0, z)) :
    gapDerivative (fun v => S v - v.1 ^ 2 * E v) (0, z) = gapDerivative S (0, z) ∧
      fderiv ℝ (gapDerivative (fun v => S v - v.1 ^ 2 * E v)) (0, z) =
        fderiv ℝ (gapDerivative S) (0, z) := by
  have hEq : gapDerivative (fun v => S v - v.1 ^ 2 * E v) =ᶠ[𝓝 (0, z)]
      (fun p => gapDerivative S p - p.1 ^ 2 * gapDerivative E p) := radialD_corrected_eventually hS hE
  have hSd : DifferentiableAt ℝ (gapDerivative S) (0, z) := by
    unfold gapDerivative
    exact ((hS.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  have hEd : DifferentiableAt ℝ (gapDerivative E) (0, z) := by
    unfold gapDerivative
    exact ((hE.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  have hFst : HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, z) :=
    hasFDerivAt_fst
  have hProd := (hFst.pow 2).mul hEd.hasFDerivAt
  have hZero : HasFDerivAt ((fun p : ℝ × ℝ => p.1 ^ 2) * gapDerivative E)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, z) := by simpa using hProd
  constructor
  · simpa using hEq.eq_of_nhds
  · rw [Filter.EventuallyEq.fderiv_eq hEq]
    change fderiv ℝ (gapDerivative S - (fun p : ℝ × ℝ => p.1 ^ 2) * gapDerivative E) (0, z) = _
    rw [fderiv_sub hSd hZero.differentiableAt, hZero.fderiv, sub_zero]

open private normalized_smooth normalized_deficit_derivative
  local_boundary_strict_monotonicity scalar_stationary_path positive_second_derivative_minimum
  boundary_slice_derivative boundary_mixed_derivative from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.BoundaryDepthOptimization

private theorem reducedJointProfile_smooth {c z : ℝ} (hc : c ∈ Ioo 0 1) (hz : 0 < z) :
    ContDiffAt ℝ 3 (reducedJointProfile c) (0, z, z) := by
  have hB := (jointScaledMixed_smooth_zero (q := z) hc hz).1
  obtain ⟨hD, hPos⟩ := jointSeparation_smooth_pos (q := z) hc hz
  have hE := (smooth_scaledGain hB hD hPos).1
  have hF := normalized_smooth hc hz
  unfold reducedJointProfile
  fun_prop

private theorem reducedJointProfile_strict_to_boundary {c z : ℝ}
    (hRoot : anchorRadialNumerator c = 0) (hz : 0 < z) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, z, z), p.2.1 < p.2.2 →
      reducedJointProfile c (p.1, p.2.1, p.2.1) < reducedJointProfile c p := by
  obtain ⟨hc, hRad⟩ := radial_threshold_data hRoot
  have hF := normalized_smooth hc hz
  have hS := reducedJointProfile_smooth hc hz
  obtain ⟨hD, hPositive⟩ := jointSeparation_smooth_pos (q := z) hc hz
  have hE := (smooth_scaledGain (jointScaledMixed_smooth_zero (q := z) hc hz).1 hD hPositive).1
  have hEq : fderiv ℝ (reducedJointProfile c) (0, z, z) (0, 0, 1) =
      fderiv ℝ (normalizedHessian c) (0, z, z) (0, 0, 1) :=
    reduced_deficit_derivative (hF.differentiableAt (by norm_num)) (hE.differentiableAt (by norm_num))
  apply local_boundary_strict_monotonicity ((hS.eventually (by norm_num)).mono fun _ hp =>
    hp.differentiableAt (by norm_num))
  · exact (hS.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  · rw [hEq, normalized_deficit_derivative hc hz]
    positivity

private def reducedJointBoundary (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  reducedJointProfile c (p.1, p.2, p.2)

private theorem reducedJointBoundary_stationary {c z : ℝ}
    (hRoot : anchorRadialNumerator c = 0) (hz : 0 < z)
    (hBal : 2 * (anchorScaleCoefficient c 1 + radialCoefficient c c 1) * z ^ 5 = 3 * leadingGap c 1) :
    ∃ y : ℝ → ℝ, y 0 = z ∧ ContDiffAt ℝ 2 y 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), gapDerivative (reducedJointBoundary c) (t, y t) = 0) ∧
      HasDerivAt y (-(fderiv ℝ (gapDerivative (boundaryProfile c)) (0, z)) (1, 0) /
        gapDerivative (gapDerivative (boundaryProfile c)) (0, z)) 0 ∧
      ∃ ε>0, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ r ∈ Ioo (z - ε) (z + ε), r ≠ y t →
        reducedJointBoundary c (t, y t) < reducedJointBoundary c (t, r) := by
  obtain ⟨hc, hRad⟩ := radial_threshold_data hRoot
  let lift (p : ℝ × ℝ) := (p.1, p.2, p.2)
  have hLift : ContDiffAt ℝ 3 lift (0, z) := by unfold lift; fun_prop
  obtain ⟨hS, _, hSecond, _, _, _, _, _, _, _, _, _, _⟩ := radial_stationary_branch hRoot hz hBal
  change ContDiffAt ℝ 3 (boundaryProfile c) (0, z) at hS
  change gapDerivative (gapDerivative (boundaryProfile c)) (0, z) = _ at hSecond
  have hJS : ContDiffAt ℝ 3 (reducedJointBoundary c) (0, z) :=
    (reducedJointProfile_smooth hc hz).comp (0, z) hLift
  obtain ⟨hD, hPositive⟩ := jointSeparation_smooth_pos (q := z) hc hz
  have hE := (smooth_scaledGain (jointScaledMixed_smooth_zero (q := z) hc hz).1 hD hPositive).1
  have hBE : ContDiffAt ℝ 3
      (scaledGain (jointScaledMixed c) (jointSeparation c) ∘ lift) (0, z) := by
    have hAt : ContDiffAt ℝ 3 (scaledGain (jointScaledMixed c) (jointSeparation c))
        (lift (0, z)) := hE
    exact ContDiffAt.comp (0, z) hAt hLift
  have hJet := radialD_jet_unchanged hS hBE
  change gapDerivative (reducedJointBoundary c) (0, z) =
      gapDerivative (boundaryProfile c) (0, z) ∧
    fderiv ℝ (gapDerivative (reducedJointBoundary c)) (0, z) =
      fderiv ℝ (gapDerivative (boundaryProfile c)) (0, z) at hJet
  have hRootStationary : gapDerivative (reducedJointBoundary c) (0, z) = 0 := by
    rw [hJet.1, (boundary_slice_derivative hc hz).1]
    apply (sub_eq_zero).2
    apply (eq_div_iff (pow_ne_zero 4 hz.ne')).2
    linear_combination hBal
  have hPosRadius : 0 < gapDerivative (gapDerivative (reducedJointBoundary c)) (0, z) := by
    change 0 < fderiv ℝ (gapDerivative (reducedJointBoundary c)) (0, z) (0, 1)
    rw [hJet.2]
    change 0 < gapDerivative (gapDerivative (boundaryProfile c)) (0, z)
    rw [hSecond]
    have hA := anchorScaleCoefficient_pos zero_lt_one (by simpa using hc.2)
    have hB := leadingGap_pos zero_lt_one (by simpa using hc.2)
    positivity
  obtain ⟨y, hy0, hy, hyStat, hDer⟩ := scalar_stationary_path hJS hRootStationary hPosRadius.ne'
  have hyT : Tendsto y (𝓝 0) (𝓝 z) := by rw [← hy0]; exact hy.continuousAt.tendsto
  have hAt : gapDerivative (gapDerivative (reducedJointBoundary c)) (0, z) =
      gapDerivative (gapDerivative (boundaryProfile c)) (0, z) := by
    unfold gapDerivative
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) hJet.2
  rw [hJet.2, hAt] at hDer
  exact ⟨y, hy0, hy, hyStat, hDer, positive_second_derivative_minimum hJS hyT hyStat hPosRadius⟩

open private uniform_normalized_depths from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RestrictedDepthAttainment

open AllPathWeakGap FiniteScaleWeakGapLocalization ProfileHalfGap GlobalDirectionGain

set_option maxHeartbeats 500000 in
-- The centered profile and the scale-dependent infimum contribute large unfolded expressions.
private theorem joint_sublevel_localization {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let H (t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (t ^ 5) rho) p.1 p.2
    let I (t : ℝ) := sInf (H t '' cappedUnitDirections)
    ∃ z > 0,
      centeredProfile (anchorScaleCoefficient rho 1) (leadingGap rho 1) (radialCoefficient rho rho 1) 0 z =
        sInf (centeredProfile (anchorScaleCoefficient rho 1) (leadingGap rho 1)
          (radialCoefficient rho rho 1) 0 '' Ioi 0) ∧
      2 * (anchorScaleCoefficient rho 1 + radialCoefficient rho rho 1) * z ^ 5 = 3 * leadingGap rho 1 ∧
      ∀ ε>0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∀ p ∈ cappedUnitDirections, H t p < I t + t ^ 5 →
          |(p.1.2 - p.1.1) / 2 / t - z|<ε ∧ |(1 - (p.1.1 + p.1.2) / 2) / t - z|<ε := by
  intro H I
  let A := anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let b := leadingGap rho 1
  let F := centeredProfile A b D 0
  let P := sInf (F '' Ioi 0)
  obtain ⟨hrho, hD₀⟩ := radial_threshold_data hRoot
  let A₀ := (30 * rho ^ 2 - 33 * rho + 36) / (1 - rho)
  let D₀ := rho * (76 - 106 * rho + 72 * rho ^ 2) / (4 * (1 - rho) ^ 2)
  have hA : A = A₀ := by simp [A, A₀, anchorScaleCoefficient]
  have hD : D = D₀ := by
    obtain ⟨_, hLimit⟩ := critical_radial_quadratic_coefficient (m := 1) hrho.1 zero_lt_one
      (by simpa using hrho.2) (by simpa using hRoot)
    have hCont : ContinuousAt (radialCoefficient rho rho) 1 := by
      have hPos : 0 < 1 - rho := sub_pos.mpr hrho.2
      unfold radialCoefficient U
      fun_prop (disch := simp [hPos.ne', hrho.1.ne'])
    exact tendsto_nhds_unique hCont.tendsto (by simpa only [mul_one, one_pow] using hLimit)
  obtain ⟨y, hy, C, hC, eta, hEta, hLoc⟩ := (finite_scale_weak_gap_localization hRoot).2
  let z := y 0
  have hz : 0 < z := (hy 0).1
  have hP : 0 < P := by
    simpa only [P, F, hA, hD, b, A₀, D₀] using (hy 0).2.1
  have hzMin : F z = P := by
    simpa only [P, F, hA, hD, b, A₀, D₀, z] using (hy 0).2.2
  have hApos : 0 < A := anchorScaleCoefficient_pos zero_lt_one (by simpa using hrho.2)
  have hbpos : 0 < b := leadingGap_pos zero_lt_one (by simpa using hrho.2)
  obtain ⟨u, hu, _, _⟩ := centered_profile_optimizer hApos hbpos hD₀
  have huP : F (u 0) = P := (hu 0).2.2.1
  have hzEq : z = u 0 := by
    have hh : A * (z - u 0) ^ 2 ≤ F z - F (u 0) := (hu 0).2.2.2.1 z hz
    rw [hzMin, huP, sub_self] at hh
    by_contra hn
    exact (not_lt_of_ge hh) (mul_pos hApos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))
  have hBalance : 2 * (A + D) * z ^ 5 = 3 * b := by
    have hBal := (hu 0).2.1
    change 2 * (u 0) ^ 4 * (A * u 0 + D * max 0 (u 0 - 0)) = 3 * b at hBal
    rw [← hzEq, sub_zero, max_eq_right hz.le] at hBal
    linear_combination hBal
  let δ (t : ℝ) := t + t ^ 3 / P
  let valid (t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) := p ∈ cappedUnitDirections ∧ H t p < I t + t ^ 5
  let e (t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) := t + (H t p - I t) / (t ^ 2 * P)
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hδ : Tendsto δ (𝓝[>] 0) (𝓝 0) := by simpa [δ] using hT.add ((hT.pow 3).div_const P)
  have heBound (t : ℝ) (ht : 0 < t) (p) (hp : valid t p) : e t p ≤ δ t := by
    have hEq : t ^ 3 / P = t ^ 5 / (t ^ 2 * P) := by field_simp [ht.ne', hP.ne']
    dsimp [e, δ]
    rw [hEq]
    exact add_le_add (le_refl t)
      (div_le_div_of_nonneg_right (by linarith only [hp.2])
        (mul_nonneg (pow_nonneg ht.le 2) hP.le))
  have heLoc (t : ℝ) (ht : 0 < t) (p) (hp : valid t p) (he : e t p < eta) :
      |(p.1.2 - p.1.1) / 2 / (t * z) - 1| + |(p.1.1 + p.1.2) / 2 - (1 - t * z)|/(t * z)
        ≤ C * Real.sqrt (e t p) := by
    have h := hLoc hrho ht (show (0 : ℝ) ∈ Icc 0 1 by norm_num) p hp.1
    simp only [div_self hrho.1.ne', sub_self, zero_div, abs_zero, zero_add,
      max_eq_right (hy 0).1.le, mul_zero, sub_zero, mul_one] at h
    revert he
    simpa only [e, P, F, hA, hD, b, A₀, D₀, z, H, I] using (fun hn => (h hn).1)
  let depthValid (t : ℝ) (x : ℝ × ℝ) := ∃ d : ℝ × ℝ, valid t (x, d)
  have hUnif := uniform_normalized_depths hz hC hEta hδ depthValid (fun t _ => δ t)
    (fun _ _ _ _ => le_rfl) (by
      intro t ht x hx hδt
      obtain ⟨d, hd⟩ := hx
      have he := heBound t ht (x, d) hd
      exact (heLoc t ht (x, d) hd (he.trans_lt hδt)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) hC))
  exact ⟨z, hz, hzMin, hBalance, fun ε hε =>
    (hUnif ε hε).mono fun _ h p hp hn => h p.1 ⟨p.2, hp, hn⟩⟩

set_option maxHeartbeats 700000 in
-- The feasibility and equality cases compare several expressions for the same Hessian value.
private theorem joint_depth_direction_minimum {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let H (t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (t ^ 5) rho) p.1 p.2
    let I (t : ℝ) := sInf (H t '' cappedUnitDirections)
    ∃ z > 0,
      centeredProfile (anchorScaleCoefficient rho 1) (leadingGap rho 1) (radialCoefficient rho rho 1) 0 z =
        sInf (centeredProfile (anchorScaleCoefficient rho 1) (leadingGap rho 1)
          (radialCoefficient rho rho 1) 0 '' Ioi 0) ∧
      2 * (anchorScaleCoefficient rho 1 + radialCoefficient rho rho 1) * z ^ 5 = 3 * leadingGap rho 1 ∧
      ∃ y : ℝ → ℝ, y 0 = z ∧ ContDiffAt ℝ 2 y 0 ∧
        (∀ᶠ t in 𝓝 0, gapDerivative (reducedJointBoundary rho) (t, y t) = 0) ∧
        HasDerivAt y (-(fderiv ℝ (gapDerivative (boundaryProfile rho)) (0, z)) (1, 0) /
          gapDerivative (gapDerivative (boundaryProfile rho)) (0, z)) 0 ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), let x := depths (t, y t, y t)
        let d := jointDirection rho (t, y t, y t)
        (x, d) ∈ cappedUnitDirections ∧ H t (x, d) = I t ∧
          ∀ p ∈ cappedUnitDirections, H t p = I t ↔ p.1 = x ∧ (p.2 = d ∨ p.2 = -d) := by
  intro H I
  obtain ⟨hrho, _⟩ := radial_threshold_data hRoot
  obtain ⟨z, hz, hzMin, hBal, hLoc⟩ := joint_sublevel_localization hRoot
  obtain ⟨y, hy0, hy, hyStat, hyDeriv, ε, hε, hMin⟩ := reducedJointBoundary_stationary hRoot hz hBal
  have hTrend : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htTrend : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hSmallTrial := (htTrend.mul hTrend).eventually (Iio_mem_nhds (show 0 * z < 1 / 2 by norm_num))
  have hSmallTime : Tendsto (fun t : ℝ => |t|) (𝓝[>] 0) (𝓝 0) := by simpa using htTrend.abs
  have hTree := reducedJointProfile_strict_to_boundary hRoot hz
  have hDCont := (jointSeparation_smooth_pos (q := z) hrho hz).1.continuousAt
  have hDPos := (jointSeparation_smooth_pos (q := z) hrho hz).2
  have hPositive := hDCont.eventually (Ioi_mem_nhds hDPos)
  obtain ⟨θ, hθ, hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hTree.and hPositive)
  have hTime := hSmallTime.eventually (Iio_mem_nhds hθ)
  have hTrialLocal := (htTrend.prodMk_nhds (hTrend.prodMk_nhds hTrend)).eventually hPositive
  have htPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hyPos := hTrend.eventually (Ioi_mem_nhds hz)
  obtain ⟨hBdd, _, _, _, _⟩ := directional_approximation hrho hRoot
  refine ⟨z, hz, hzMin, hBal, y, hy0, hy, hyStat, hyDeriv, ?_⟩
  filter_upwards [htPos, hyPos, hTime, hLoc (min θ ε) (lt_min hθ hε), hSmallTrial,
    hTrialLocal, hMin.filter_mono nhdsWithin_le_nhds] with t ht hY htθ hLocT hSmall hTrialD hMinT
  let trial := depths (t, y t, y t)
  let dStar := jointDirection rho (t, y t, y t)
  let sStar := (trial, dStar)
  have hypos : 0 < y t := hY
  have htY := mul_pos ht hypos
  have hTrial : trial ∈ depthTriangle 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [trial, depths] at * <;> linarith only [htY, hSmall]
  obtain ⟨hdStar, hValue, hDirMin⟩ := reduced_joint_profile_exact hrho hRoot ht hypos hTrial hTrialD
  have hsStar : sStar ∈ cappedUnitDirections := ⟨hTrial, hdStar⟩
  change (sStar ∈ cappedUnitDirections) ∧ H t sStar = I t ∧
    (∀ p ∈ cappedUnitDirections, H t p = I t ↔ p.1 = trial ∧ (p.2 = dStar ∨ p.2 = -dStar))
  have hLocalComparison (p : (ℝ × ℝ) × (ℝ × ℝ)) (hp : p ∈ cappedUnitDirections)
      (hpNear : H t p < I t + t ^ 5) :
      H t sStar ≤ H t p ∧ (H t p = H t sStar → p.1 = trial ∧ (p.2 = dStar ∨ p.2 = -dStar)) := by
    let r := (p.1.2 - p.1.1) / 2 / t
    let q := (1 - (p.1.1 + p.1.2) / 2) / t
    have hX : depths (t, r, q) = p.1 := by
      apply Prod.ext <;> dsimp [depths, r, q] <;> field_simp [ht.ne'] <;> ring
    have hr : 0 < r := div_pos (div_pos (sub_pos.mpr hp.1.2.1) (by norm_num)) ht
    have hFeas : depths (t, r, q) ∈ depthTriangle 1 := hX.symm ▸ hp.1
    have hRq : r ≤ q := by
      have hV : 1 - t * q + t * r ≤ 1 := hFeas.2.2
      exact le_of_mul_le_mul_left (by linarith only [hV] : t * r ≤ t * q) ht
    have ⟨hrNear, hqNear⟩ := hLocT p hp hpNear
    have hPBall : (t, r, q) ∈ Metric.ball ((0, z, z) : ℝ × ℝ × ℝ) θ := by
      simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
      exact ⟨htθ, hrNear.trans_le (min_le_left _ _), hqNear.trans_le (min_le_left _ _)⟩
    have hRI : r ∈ Ioo (z - ε) (z + ε) := by
      have hh := abs_lt.mp (hrNear.trans_le (min_le_right _ _))
      exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
    have hLocalRad (hn : r ≠ y t) :
        reducedJointProfile rho (t, y t, y t) < reducedJointProfile rho (t, r, r) :=
      hMinT r hRI hn
    have hLocalRadLe :
        reducedJointProfile rho (t, y t, y t) ≤ reducedJointProfile rho (t, r, r) := by
      by_cases hn : r = y t
      · rw [hn]
      · exact (hLocalRad hn).le
    have hDef := (hBall (t, r, q) hPBall).1
    have hDefLe : reducedJointProfile rho (t, r, r) ≤ reducedJointProfile rho (t, r, q) := by
      rcases lt_or_eq_of_le hRq with hh | hh
      · exact (hDef hh).le
      · rw [hh]
    obtain ⟨_, _, hOpt⟩ := reduced_joint_profile_exact hrho hRoot ht hr hFeas (hBall (t, r, q) hPBall).2
    have hEval : H t sStar = diagonalCurvature rho 1 + t ^ 2 * reducedJointProfile rho (t, y t, y t) :=
      hValue
    have hLower : diagonalCurvature rho 1 + t ^ 2 * reducedJointProfile rho (t, r, q) ≤ H t p := by
      have hh := (hOpt p.2 hp.2).1
      simpa [H, hX] using hh
    have hT2 := pow_pos ht 2
    have hBound := hLocalRadLe.trans hDefLe
    have hTotal : H t sStar ≤ H t p := by
      rw [hEval]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left hBound hT2.le) _).trans hLower
    refine ⟨hTotal, ?_⟩
    intro he
    have hUp : reducedJointProfile rho (t, r, q) ≤ reducedJointProfile rho (t, y t, y t) := by
      rw [he, hEval] at hLower
      exact le_of_mul_le_mul_left (le_of_add_le_add_left hLower) hT2
    have rEq : r = y t := by
      by_contra hn
      exact (not_lt_of_ge (hDefLe.trans hUp)) (hLocalRad hn)
    have qEq : r = q := by
      rcases lt_or_eq_of_le hRq with h | h
      · exact False.elim ((not_lt_of_ge (hUp.trans hLocalRadLe)) (hDef h))
      · exact h
    have hPair : p.1 = trial := by simpa [trial, ← qEq, rEq] using hX.symm
    have hDir : p.2 = dStar ∨ p.2 = -dStar := by
      apply (hDirMin p.2 hp.2).2.mp
      change lineHessian (normalizeCost 1 0 (t ^ 5) rho) trial p.2 = _
      rw [← hPair]
      exact he.trans hEval
    exact ⟨hPair, hDir⟩
  have hInf : H t sStar = I t := by
    apply le_antisymm _ (csInf_le (hBdd t ht) ⟨sStar, hsStar, rfl⟩)
    by_contra! hn
    have hThreshold : I t < min (H t sStar) (I t + t ^ 5) :=
      lt_min hn (lt_add_of_pos_right _ (pow_pos ht 5))
    obtain ⟨_, ⟨p, hp, rfl⟩, hpSmall⟩ := exists_lt_of_csInf_lt
      (show (H t '' cappedUnitDirections).Nonempty from ⟨H t sStar, sStar, hsStar, rfl⟩) hThreshold
    exact (not_lt_of_ge (hLocalComparison p hp (hpSmall.trans_le (min_le_right _ _))).1)
      (hpSmall.trans_le (min_le_left _ _))
  refine ⟨hsStar, hInf, ?_⟩
  intro p hp
  constructor
  · intro he
    have hpNear : H t p < I t + t ^ 5 := he ▸ lt_add_of_pos_right _ (pow_pos ht 5)
    exact (hLocalComparison p hp hpNear).2 (he.trans hInf.symm)
  · rintro ⟨hPair, hDir⟩
    have hEq := (hDirMin p.2 hp.2).2.mpr hDir
    rw [← hInf]
    change lineHessian (normalizeCost 1 0 (t ^ 5) rho) p.1 p.2 = _
    rw [hPair]
    exact hEq.trans hValue.symm

private theorem joint_direction_mean_coefficient {rho z : ℝ} (hrho : rho ∈ Ioo 0 1) (hz : 0 < z)
    {y : ℝ → ℝ} (hy : Tendsto y (𝓝[>] 0) (𝓝 z)) :
    let K := rho * (-76 + 106 * rho - 72 * rho ^ 2) * z ^ 2 / (2 * (1 - rho) ^ 2)
    let G := lineHessian (normalizeCost 1 0 0 rho) (1, 1) meanDirection -
      lineHessian (normalizeCost 1 0 0 rho) (1, 1) gapDirection
    Tendsto (fun t => (jointDirectionCoeffs rho (t, y t, y t)).1 / t ^ 2)
      (𝓝[>] 0) (𝓝 (-K / G)) := by
  intro K G
  let p (t : ℝ) := (t, y t, y t)
  let b (t : ℝ) := jointScaledMixed rho (p t)
  let d (t : ℝ) := jointSeparation rho (p t)
  let e (t : ℝ) := scaledGain (jointScaledMixed rho) (jointSeparation rho) (p t)
  let T (t : ℝ) := d t + t ^ 4 * e t
  let B (t : ℝ) := t ^ 2 * b t
  let N (t : ℝ) := Real.sqrt ((B t) ^ 2 + (T t) ^ 2)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : Tendsto p (𝓝[>] 0) (𝓝 (0, z, z)) := ht.prodMk_nhds (hy.prodMk_nhds hy)
  obtain ⟨hbSmooth, hb0⟩ := jointScaledMixed_smooth_zero (q := z) hrho hz
  obtain ⟨hdSmooth, hdPos⟩ := jointSeparation_smooth_pos (q := z) hrho hz
  have hbAt : jointScaledMixed rho (0, z, z) = K := by rw [hb0]; unfold K; ring
  have hdAt : jointSeparation rho (0, z, z) = G := by
    simpa [jointSeparation, G] using (anchorSeparation_zero_eq (r := z) (q := z) hrho.2)
  have hG : 0 < G := hdAt ▸ hdPos
  have heSmooth := (smooth_scaledGain hbSmooth hdSmooth hdPos).1
  have hb : Tendsto b (𝓝[>] 0) (𝓝 K) := by
    rw [← hbAt]
    exact hbSmooth.continuousAt.tendsto.comp hp
  have hd : Tendsto d (𝓝[>] 0) (𝓝 G) := by
    rw [← hdAt]
    exact hdSmooth.continuousAt.tendsto.comp hp
  have he : Tendsto e (𝓝[>] 0)
      (𝓝 (scaledGain (jointScaledMixed rho) (jointSeparation rho) (0, z, z))) :=
    heSmooth.continuousAt.tendsto.comp hp
  have hT : Tendsto T (𝓝[>] 0) (𝓝 G) := by simpa [T] using hd.add ((ht.pow 4).mul he)
  have hB : Tendsto B (𝓝[>] 0) (𝓝 0) := by simpa [B] using (ht.pow 2).mul hb
  have hN : Tendsto N (𝓝[>] 0) (𝓝 G) := by
    have hv : Tendsto (fun t => (B t) ^ 2 + (T t) ^ 2) (𝓝[>] 0) (𝓝 (0 ^ 2 + G ^ 2)) :=
      (hB.pow 2).add (hT.pow 2)
    simpa [N, Function.comp_def, Real.sqrt_sq hG.le] using Real.continuous_sqrt.continuousAt.tendsto.comp hv
  apply (hb.neg.div hN hG.ne').congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t htPos
  have htNe : t ≠ 0 := ne_of_gt htPos
  change -b t / N t = (-(t ^ 2 * b t) / N t) / t ^ 2
  field_simp [htNe]

private theorem unordered_increment {f : ℝ → ℝ} {u v : ℝ}
    (hDiff : ∀ x ∈ uIcc u v, DifferentiableAt ℝ f x) :
    ∃ c ∈ uIcc u v, f v - f u = (v - u) * deriv f c := by
  have hCase {a b : ℝ} (hab : a < b) (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x) :
      ∃ c ∈ Icc a b, f b - f a = (b - a) * deriv f c := by
    obtain ⟨c, hc, hSlope⟩ := exists_deriv_eq_slope f hab
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
    have hEq := (eq_div_iff (sub_pos.mpr hab).ne').1 hSlope
    exact ⟨c, Ioo_subset_Icc_self hc, by linear_combination -hEq⟩
  rcases lt_trichotomy u v with hab | hab | hab
  · rw [uIcc_of_lt hab] at hDiff ⊢
    exact hCase hab hDiff
  · subst v
    exact ⟨u, left_mem_uIcc, by simp⟩
  · rw [uIcc_of_gt hab] at hDiff ⊢
    obtain ⟨c, hc, hEq⟩ := hCase hab hDiff
    exact ⟨c, hc, by linear_combination -hEq⟩

set_option maxHeartbeats 350000 in
-- The mean-value argument builds a filter-local family of intermediate points.
private theorem displacement_from_stationary_equations
    {phi psi : ℝ × ℝ → ℝ} {y v : ℝ → ℝ} {z : ℝ}
    (hPhi : ContDiffAt ℝ 1 phi (0, z)) (hPsi : ContinuousAt psi (0, z))
    (hD : gapDerivative phi (0, z) ≠ 0)
    (hy : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 z))
    (hv : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 z))
    (hSolve : ∀ᶠ t in 𝓝[>] (0 : ℝ), phi (t, y t) = t ^ 2 * psi (t, y t) ∧ phi (t, v t) = 0) :
    Tendsto (fun t => (y t - v t) / t ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (psi (0, z) / gapDerivative phi (0, z))) := by
  classical
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hLocal := (hPhi.eventually (by norm_num)).mono fun _ hp =>
    hp.differentiableAt (by norm_num)
  obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hLocal
  have hNear :
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u ∈ uIcc (v t) (y t), DifferentiableAt ℝ phi (t, u) := by
    filter_upwards [(ht.prodMk_nhds hy).eventually (Metric.ball_mem_nhds (0, z) hδ),
      (ht.prodMk_nhds hv).eventually (Metric.ball_mem_nhds (0, z) hδ)] with t hYT hVT u hu
    have hY : |t|<δ ∧ |y t - z|<δ := by
      simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, sub_zero] using hYT
    have hV : |t|<δ ∧ |v t - z|<δ := by
      simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, sub_zero] using hVT
    have hU : |u - z|<δ := by
      change min (v t) (y t) ≤ u ∧ u ≤ max (v t) (y t) at hu
      refine abs_lt.mpr ⟨?_, ?_⟩
      · have hh : -δ < min (v t) (y t) - z := by
          rw [lt_sub_iff_add_lt]
          exact lt_min (by linarith only [(abs_lt.mp hV.2).1]) (by linarith only [(abs_lt.mp hY.2).1])
        exact hh.trans_le (sub_le_sub_right hu.1 _)
      · have hh : max (v t) (y t) - z < δ := by
          rw [sub_lt_iff_lt_add]
          exact max_lt (by linarith only [(abs_lt.mp hV.2).2]) (by linarith only [(abs_lt.mp hY.2).2])
        exact (sub_le_sub_right hu.2 _).trans_lt hh
    apply hBall
    simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, sub_zero] using And.intro hY.1 hU
  have hPoint : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ c ∈ uIcc (v t) (y t),
      phi (t, y t) - phi (t, v t) = (y t - v t) * gapDerivative phi (t, c) := by
    filter_upwards [hNear] with t htNear
    have hSlice (x : ℝ) (hx : x ∈ uIcc (v t) (y t)) :
        HasDerivAt (fun u => phi (t, u)) (gapDerivative phi (t, x)) x := by
      have hLine : HasDerivAt (fun u : ℝ => (t, u)) (0, 1) x :=
        (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
      exact (htNear x hx).hasFDerivAt.comp_hasDerivAt_of_eq x hLine rfl
    obtain ⟨c, hc, hEq⟩ := unordered_increment (fun x hx => (hSlice x hx).differentiableAt)
    exact ⟨c, hc, by simpa only [(hSlice c hc).deriv] using hEq⟩
  let C (t u : ℝ) := u ∈ uIcc (v t) (y t) ∧
    phi (t, y t) - phi (t, v t) = (y t - v t) * gapDerivative phi (t, u)
  let c (t : ℝ) := if H : ∃ u, C t u then Classical.choose H else z
  have hc : ∀ᶠ t : ℝ in 𝓝[>] 0, C t (c t) := hPoint.mono fun t h => by
    have h' : ∃ u, C t u := h
    dsimp only [c]
    rw [dite_eq_left h']
    exact Classical.choose_spec h'
  have hcLo : ∀ᶠ t : ℝ in 𝓝[>] 0, min (v t) (y t) ≤ c t :=
    hc.mono fun _ h => h.1.1
  have hcHi : ∀ᶠ t : ℝ in 𝓝[>] 0, c t ≤ max (v t) (y t) :=
    hc.mono fun _ h => h.1.2
  have hcT : Tendsto c (𝓝[>] 0) (𝓝 z) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hv.min hy)
      (by simpa using hv.max hy) hcLo hcHi
  have hPhiR : ContinuousAt (gapDerivative phi) (0, z) :=
    (hPhi.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hPsiT := hPsi.tendsto.comp (ht.prodMk_nhds hy)
  have hPhiT := hPhiR.tendsto.comp (ht.prodMk_nhds hcT)
  have hNonzero := hPhiT.eventually_ne hD
  refine (hPsiT.div hPhiT hD).congr' ?_
  filter_upwards [hc, hSolve, hNonzero, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t htC htSolve htD htPos
  have hEq := htC.2
  rw [htSolve.1, htSolve.2, sub_zero] at hEq
  have htNe : t ≠ 0 := ne_of_gt htPos
  change gapDerivative phi (t, c t) ≠ 0 at htD
  change psi (t, y t) / gapDerivative phi (t, c t) = (y t - v t) / t ^ 2
  field_simp [htNe, htD]
  linear_combination hEq

private def boundaryGain (rho : ℝ) (p : ℝ × ℝ) : ℝ :=
  scaledGain (jointScaledMixed rho) (jointSeparation rho) (p.1, p.2, p.2)

private theorem boundaryGain_smooth {rho z : ℝ} (hrho : rho ∈ Ioo 0 1) (hz : 0 < z) :
    ContDiffAt ℝ 3 (boundaryGain rho) (0, z) := by
  let lift (p : ℝ × ℝ) := (p.1, p.2, p.2)
  have hLift : ContDiffAt ℝ 3 lift (0, z) := by unfold lift; fun_prop
  obtain ⟨hD, hPositive⟩ := jointSeparation_smooth_pos (q := z) hrho hz
  have hE := (smooth_scaledGain (jointScaledMixed_smooth_zero (q := z) hrho hz).1 hD hPositive).1
  have hAt : ContDiffAt ℝ 3 (scaledGain (jointScaledMixed rho) (jointSeparation rho))
      (lift (0, z)) := hE
  exact ContDiffAt.comp (0, z) hAt hLift

private theorem boundaryGain_derivative {rho z : ℝ} (hrho : rho ∈ Ioo 0 1) (hz : 0 < z) :
    let K := rho * (-76 + 106 * rho - 72 * rho ^ 2) * z ^ 2 / (2 * (1 - rho) ^ 2)
    let G := lineHessian (normalizeCost 1 0 0 rho) (1, 1) meanDirection -
      lineHessian (normalizeCost 1 0 0 rho) (1, 1) gapDirection
    gapDerivative (boundaryGain rho) (0, z) = 4 * K ^ 2 / (z * G) := by
  intro K G
  let k := rho * (-76 + 106 * rho - 72 * rho ^ 2) / (2 * (1 - rho) ^ 2)
  have hG : 0 < G := positive_collision_separation hrho.2
  have hK : K = k * z ^ 2 := by unfold K k; ring
  have hSlice (r : ℝ) (hr : 0 < r) : boundaryGain rho (0, r) = k ^ 2 / G * r ^ 4 := by
    obtain ⟨hB, hB0⟩ := jointScaledMixed_smooth_zero (q := r) hrho hr
    obtain ⟨hD, hDPos⟩ := jointSeparation_smooth_pos (q := r) hrho hr
    have hD0 : jointSeparation rho (0, r, r) = G := by
      simpa [jointSeparation, G] using (anchorSeparation_zero_eq (r := r) (q := r) hrho.2)
    change scaledGain (jointScaledMixed rho) (jointSeparation rho) (0, r, r) = _
    rw [(smooth_scaledGain hB hD hDPos).2, hB0, hD0]
    unfold k
    ring
  have hEq : (fun r => boundaryGain rho (0, r)) =ᶠ[𝓝 z] (fun r => k ^ 2 / G * r ^ 4) :=
    (show ∀ᶠ r in 𝓝 z, 0 < r from Ioi_mem_nhds hz).mono fun r hr => hSlice r hr
  have hSmooth := boundaryGain_smooth hrho hz
  have hLine : HasDerivAt (fun r : ℝ => (0, r)) ((0, 1) : ℝ × ℝ) z :=
    (hasDerivAt_const z (0 : ℝ)).prodMk (hasDerivAt_id z)
  have hL := ((hSmooth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    z hLine rfl).deriv
  change deriv (fun r => boundaryGain rho (0, r)) z = gapDerivative (boundaryGain rho) (0, z) at hL
  rw [← hL, hEq.deriv_eq, ((hasDerivAt_pow 4 z).const_mul (k ^ 2 / G)).deriv, hK]
  field_simp [hz.ne', hG.ne']
  ring

private theorem joint_branch_displacement {rho z : ℝ} (hrho : rho ∈ Ioo 0 1) (hz : 0 < z)
    {y v : ℝ → ℝ} (hy : Tendsto y (𝓝[>] 0) (𝓝 z)) (hv : Tendsto v (𝓝[>] 0) (𝓝 z))
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), gapDerivative (reducedJointBoundary rho) (t, y t) = 0 ∧
      gapDerivative (boundaryProfile rho) (t, v t) = 0)
    (hD : 0 < gapDerivative (gapDerivative (boundaryProfile rho)) (0, z)) :
    let K := rho * (-76 + 106 * rho - 72 * rho ^ 2) * z ^ 2 / (2 * (1 - rho) ^ 2)
    let G := lineHessian (normalizeCost 1 0 0 rho) (1, 1) meanDirection -
      lineHessian (normalizeCost 1 0 0 rho) (1, 1) gapDirection
    Tendsto (fun t => (y t - v t) / t ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (4 * K ^ 2 / (z * G * gapDerivative (gapDerivative (boundaryProfile rho)) (0, z)))) := by
  intro K G
  let S := boundaryProfile rho
  let E := boundaryGain rho
  have hS : ContDiffAt ℝ 3 S (0, z) := by
    let lift (p : ℝ × ℝ) := (p.1, p.2, p.2)
    have hLift : ContDiffAt ℝ 3 lift (0, z) := by unfold lift; fun_prop
    exact (normalized_smooth hrho hz).comp (0, z) hLift
  have hE : ContDiffAt ℝ 3 E (0, z) := boundaryGain_smooth hrho hz
  have hStat := radialD_corrected_eventually hS hE
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hEq := (ht.prodMk_nhds hy).eventually hStat
  have hForm : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      gapDerivative S (t, y t) = t ^ 2 * gapDerivative E (t, y t) ∧ gapDerivative S (t, v t) = 0 := by
    filter_upwards [hEq, hs] with t he hst
    have hyStat : gapDerivative (fun p => S p - p.1 ^ 2 * E p) (t, y t) = 0 := hst.1
    rw [hyStat] at he
    exact ⟨sub_eq_zero.mp he.symm, hst.2⟩
  have hPhi : ContDiffAt ℝ 1 (gapDerivative S) (0, z) :=
    ((hS.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).of_le (by norm_num)
  have hPsi : ContinuousAt (gapDerivative E) (0, z) :=
    (hE.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hDen : gapDerivative (gapDerivative S) (0, z) ≠ 0 := hD.ne'
  have h := displacement_from_stationary_equations hPhi hPsi hDen hy hv hForm
  change Tendsto (fun t => (y t - v t) / t ^ 2) (𝓝[>] (0 : ℝ))
    (𝓝 (gapDerivative (boundaryGain rho) (0, z) / gapDerivative (gapDerivative (boundaryProfile rho)) (0, z))) at h
  have hRead : gapDerivative (boundaryGain rho) (0, z) = 4 * K ^ 2 / (z * G) := boundaryGain_derivative hrho hz
  rw [hRead, div_div] at h
  exact h

/-- The joint optimum at each small positive scale has one depth pair and two opposite directions.
The radial displacement is measured from the exact anti - diagonal optimum. -/
theorem joint_depth_direction_attainment :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let b := leadingGap rho 1
    let F := centeredProfile A b D 0
    let H (t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) := readH (rho, t ^ 5, p.1, p.2)
    let Hgap (t : ℝ) (x : ℝ × ℝ) := readH (rho, t ^ 5, x, gapDirection)
    let G := readH (rho, 0, (1, 1), meanDirection) - readH (rho, 0, (1, 1), gapDirection)
    0 < G ∧ ∃ z > 0, F z = sInf (F '' Ioi 0) ∧ 2 * (A + D) * z ^ 5 = 3 * b ∧
      let K := rho * (-76 + 106 * rho - 72 * rho ^ 2) * z ^ 2 / (2 * (1 - rho) ^ 2)
      let M := -3 * z ^ 2 * (deriv (anchorScaleCoefficient rho) 1 + deriv (radialCoefficient rho rho) 1)
        + 2 * deriv (leadingGap rho) 1 / z ^ 3
      let F₂ := 2 * (A + D) + 12 * b / z ^ 5
      0 < F₂ ∧ ∃ yJoint yGap a g : ℝ → ℝ,
        yJoint 0 = z ∧ yGap 0 = z ∧ ContDiffAt ℝ 2 yJoint 0 ∧ ContDiffAt ℝ 2 yGap 0 ∧
        HasDerivAt yJoint (-M / F₂) 0 ∧ HasDerivAt yGap (-M / F₂) 0 ∧
        Tendsto (fun t => a t / t ^ 2) (𝓝[>] 0) (𝓝 (-K / G)) ∧
        Tendsto (fun t => (yJoint t - yGap t) / t ^ 2) (𝓝[>] 0) (𝓝 (4 * K ^ 2 / (z * G * F₂))) ∧
        (∀ᶠ t in 𝓝[>] 0, let x := depths (t, yJoint t, yJoint t)
          let d := a t • meanDirection + g t • gapDirection
          0 < g t ∧ (x, d) ∈ cappedUnitDirections ∧ H t (x, d) = sInf (H t '' cappedUnitDirections) ∧
          ∀ p ∈ cappedUnitDirections, H t p = sInf (H t '' cappedUnitDirections) ↔
            p.1 = x ∧ (p.2 = d ∨ p.2 = -d)) ∧
        ∀ᶠ t in 𝓝[>] 0, let x := depths (t, yGap t, yGap t)
          x ∈ depthTriangle 1 ∧ Hgap t x = sInf (Hgap t '' depthTriangle 1) ∧
            ∀ v ∈ depthTriangle 1, v ≠ x → Hgap t x < Hgap t v := by
  intro readH rho hRoot A D b F H Hgap G
  obtain ⟨hrho, hD⟩ := radial_threshold_data hRoot
  obtain ⟨z, hz, hMin, hBal, y, hy0, hy, hyStat, hyDeriv, hJoint⟩ := joint_depth_direction_minimum hRoot
  obtain ⟨zGap, hzGap, hGapMin, v, hv0, hv, hvStat, hvDeriv, hRestricted⟩ :=
    RestrictedDepthAttainment.restricted_depth_attainment hRoot
  have hA : 0 < A := anchorScaleCoefficient_pos zero_lt_one (by simpa using hrho.2)
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hrho.2)
  obtain ⟨u, hu, _, _⟩ := centered_profile_optimizer hA hb hD
  have huMin : F (u 0) = sInf (F '' Ioi 0) := (hu 0).2.2.1
  have hUnique (r : ℝ) (hr : 0 < r) (hMin : F r = sInf (F '' Ioi 0)) : r = u 0 := by
    have h := (hu 0).2.2.2.1 r hr
    change A * (r - u 0) ^ 2 ≤ F r - F (u 0) at h
    rw [hMin, huMin, sub_self] at h
    by_contra hn
    exact (not_lt_of_ge h) (mul_pos hA (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))
  have hSame : zGap = z := (hUnique zGap hzGap hGapMin).trans (hUnique z hz hMin).symm
  rw [hSame] at hv0 hvDeriv
  have hGT : jointSeparation rho (0, z, z) = G := by
    simpa [jointSeparation, G, readH] using (anchorSeparation_zero_eq (r := z) (q := z) hrho.2)
  have hG : 0 < G := hGT ▸ (jointSeparation_smooth_pos (q := z) hrho hz).2
  refine ⟨hG, z, hz, hMin, hBal, ?_⟩
  intro K M F₂
  have hF₂ : 0 < F₂ := by
    dsimp [F₂]
    positivity
  obtain ⟨_, _, hSecond, _, hMixed, _, _, _, _, _, _, _, _⟩ := radial_stationary_branch hRoot hz hBal
  change gapDerivative (gapDerivative (boundaryProfile rho)) (0, z) = F₂ at hSecond
  change fderiv ℝ (gapDerivative (boundaryProfile rho)) (0, z) (1, 0) = M at hMixed
  rw [hSecond, hMixed] at hyDeriv
  have hyT : Tendsto y (𝓝[>] 0) (𝓝 z) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hvT : Tendsto v (𝓝[>] 0) (𝓝 z) := by
    rw [← hv0]
    exact hv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let a (t : ℝ) := (jointDirectionCoeffs rho (t, y t, y t)).1
  let g (t : ℝ) := (jointDirectionCoeffs rho (t, y t, y t)).2
  have hBranches : ∀ᶠ t in 𝓝[>] 0,
      gapDerivative (reducedJointBoundary rho) (t, y t) = 0 ∧
        gapDerivative (boundaryProfile rho) (t, v t) = 0 :=
    (hyStat.and hvStat).filter_mono nhdsWithin_le_nhds
  have hDisplacement := joint_branch_displacement hrho hz hyT hvT hBranches (hSecond ▸ hF₂)
  rw [hSecond] at hDisplacement
  refine ⟨hF₂, y, v, a, g, hy0, hv0, hy, hv, hyDeriv, hvDeriv,
    joint_direction_mean_coefficient hrho hz hyT, hDisplacement, ?_, hRestricted⟩
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp := ht.prodMk_nhds (hyT.prodMk_nhds hyT)
  have hPos := ((jointSeparation_smooth_pos (q := z) hrho hz).1.continuousAt.tendsto.comp hp).eventually
    (Ioi_mem_nhds ((jointSeparation_smooth_pos (q := z) hrho hz).2))
  filter_upwards [hJoint, hPos] with t htJoint htPos
  refine ⟨?_, htJoint⟩
  have hGain : 0 ≤ scaledGain (jointScaledMixed rho) (jointSeparation rho) (t, y t, y t) := by
    unfold scaledGain
    exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (add_nonneg (Real.sqrt_nonneg _) htPos.le)
  have hNum : 0 < jointSeparation rho (t, y t, y t) +
      t ^ 4 * scaledGain (jointScaledMixed rho) (jointSeparation rho) (t, y t, y t) :=
    add_pos_of_pos_of_nonneg htPos (mul_nonneg (by positivity) hGain)
  dsimp only [g, jointDirectionCoeffs]
  exact div_pos hNum (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hNum)))

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDepthDirection
