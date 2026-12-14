/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreementVolume
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreementVolume
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Two-sided linear volume bounds for actual moving-cap branch disagreement at fixed scaled excess. -/
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactPrescribedBranchDisagreement
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOptimizerInvariantLaw
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Linear scale dependence of angular branch disagreement at fixed scaled excess. -/

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementVolume

open Set MeasureTheory
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice

private theorem sliced_volume_bounds {E : Set ((ℝ × ℝ) × ℝ)} {U V : Set (ℝ × ℝ)}
    {lower upper : ENNReal} (hE : MeasurableSet E) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hBelow : ∀ x ∈ U, lower ≤ (volume : Measure ℝ) ((fun b => (x,b)) ⁻¹' E))
    (hAbove : ∀ x ∈ V, (volume : Measure ℝ) ((fun b => (x,b)) ⁻¹' E) ≤ upper)
    (hSupport : ∀ x ∉ V, (fun b : ℝ => (x,b)) ⁻¹' E = ∅) :
    lower * (volume : Measure (ℝ × ℝ)) U ≤ (volume : Measure ((ℝ × ℝ) × ℝ)) E ∧
      (volume : Measure ((ℝ × ℝ) × ℝ)) E ≤ upper * (volume : Measure (ℝ × ℝ)) V := by
  let μ : Measure (ℝ × ℝ) := volume
  let ν : Measure ℝ := volume
  change lower * μ U ≤ (μ.prod ν) E ∧ (μ.prod ν) E ≤ upper * μ V
  rw [Measure.prod_apply hE]
  have hLv : (∫⁻ x, U.indicator (fun _ => lower) x ∂μ) = lower * μ U := by
    rw [lintegral_indicator hU,lintegral_const,Measure.restrict_apply_univ]
  have hUv : (∫⁻ x, V.indicator (fun _ => upper) x ∂μ) = upper * μ V := by
    rw [lintegral_indicator hV,lintegral_const,Measure.restrict_apply_univ]
  rw [← hLv, ← hUv]
  constructor
  · apply lintegral_mono
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact hBelow x hx
    · rw [indicator_of_notMem hx]
      exact zero_le
  · apply lintegral_mono
    intro x
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx]
      exact hAbove x hx
    · rw [indicator_of_notMem hx]
      change ν ((fun b => (x,b)) ⁻¹' E) ≤ 0
      rw [hSupport x hx,measure_empty]

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open WeightedCappedLimit SignedDirectionGain
open MovingCapWeakGap.ContactSublevelVolume

open private angle_in_basis from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreement
open private coordinateMixed from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain

private theorem exact_reflected_slice {c t b : ℝ} {x : ℝ × ℝ} {u v : ℝ}
    (hCap : c ∈ Icc 0 1) (hx : x ∈ depthTriangle 1) (hb : |t*b| < 1) :
    let H := lineHessian (normalizeCost 1 0 (t^5) c) x
    let d := u • meanDirection + v • gapDirection
    let m := H meanDirection
    let g := H gapDirection
    let B := coordinateMixed (normalizeCost 1 0 (t^5) c) x
    let mixed := (g-m)*u*v+B*(u^2-v^2)
    let center := H d + (H ((-v) • meanDirection + u • gapDirection) - H d)*(t*b)^2
    let contrast := 2*t*b*Real.sqrt (1-(t*b)^2)*mixed
    H (angleDirection d (Real.arcsin (t*b))) = center + contrast ∧
      H (angleDirection d (Real.pi-Real.arcsin (t*b))) = center - contrast := by
  intro H d m g B mixed center contrast
  let a := Real.arcsin (t*b)
  let s := Real.sqrt (1-(t*b)^2)
  have hSin : Real.sin a = t*b := Real.sin_arcsin (abs_lt.mp hb).1.le (abs_lt.mp hb).2.le
  have hCos : Real.cos a = s := Real.cos_arcsin _
  have hs : s^2 = 1-(t*b)^2 := Real.sq_sqrt (by
    have h := (sq_lt_sq).mpr (show |t*b| < |(1:ℝ)| by simpa using hb)
    linarith only [h])
  have hForm (u v : ℝ) : H (u • meanDirection + v • gapDirection) =
      m*u^2+2*B*u*v+g*v^2 :=
    recovery_basis_quadratic hCap hx u v
  have hd : d = u • meanDirection + v • gapDirection := rfl
  have hCenter :
      center =
        (m*u^2+2*B*u*v+g*v^2) +
        ((m*(-v)^2+2*B*(-v)*u+g*u^2)-(m*u^2+2*B*u*v+g*v^2))*(t*b)^2 := by
    unfold center
    rw [hd,hForm,hForm]
  change H (angleDirection d a) = center + contrast ∧
    H (angleDirection d (Real.pi-a)) = center - contrast
  rw [hd,angle_in_basis,angle_in_basis,hForm,hForm,hSin,hCos,hCenter]
  rw [Real.cos_pi_sub,Real.sin_pi_sub,hSin,hCos]
  dsimp only [contrast,mixed]
  constructor
  · linear_combination (m*u^2+2*B*u*v+g*v^2)*hs
  · linear_combination (m*u^2+2*B*u*v+g*v^2)*hs

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactCurve
open MovingCapWeakGap.ContactSublevelVolume

open private moving_joint_mixed_smooth from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactRegularity
open private mixed_at_zero separation_at_zero from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreement

noncomputable section

private abbrev Param := ℝ × ℝ × ℝ × ℝ

private def capSep (rho : ℝ) (p : Param) : ℝ :=
  jointSeparation (movingCap rho p) (p.1,p.2.2)

private def capMix (rho : ℝ) (p : Param) : ℝ :=
  movingJointMixed rho (movingCap rho p) p.2.1 (p.1,p.2.2)

private def capGain (rho : ℝ) (p : Param) : ℝ :=
  scaledGain (movingJointMixed rho (movingCap rho p) p.2.1)
    (jointSeparation (movingCap rho p)) (p.1,p.2.2)

private def axisGap (rho : ℝ) (p : Param) : ℝ :=
  capSep rho p + p.1^4*capGain rho p

private def axisLength (rho : ℝ) (p : Param) : ℝ :=
  Real.sqrt ((p.1^2*capMix rho p)^2+(axisGap rho p)^2)

private def axisScaledMean (rho : ℝ) (p : Param) : ℝ :=
  -capMix rho p/axisLength rho p

private def axisGapCoord (rho : ℝ) (p : Param) : ℝ :=
  axisGap rho p/axisLength rho p

private theorem axis_coordinates {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    let p₀ : Param := (0,k,k,k)
    ContinuousAt (axisScaledMean rho) p₀ ∧
    ContinuousAt (axisGapCoord rho) p₀ ∧
    axisScaledMean rho p₀ = 0 ∧ axisGapCoord rho p₀ = 1 := by
  intro p₀
  obtain ⟨_,hS,hSpos,hE⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk
  have hM : ContDiffAt ℝ 3 (capMix rho) p₀ := moving_joint_mixed_smooth hRho hk
  have hS' : ContinuousAt (capSep rho) p₀ := hS.continuousAt
  have hE' : ContinuousAt (capGain rho) p₀ := hE.continuousAt
  have hT : ContinuousAt (axisGap rho) p₀ := by
    unfold axisGap
    exact hS'.add ((continuous_fst.continuousAt.pow 4).mul hE')
  have hL : ContinuousAt (axisLength rho) p₀ := by
    unfold axisLength
    exact Real.continuous_sqrt.continuousAt.comp
      ((((continuous_fst.continuousAt.pow 2).mul hM.continuousAt).pow 2).add (hT.pow 2))
  have hT0 : axisGap rho p₀ = capSep rho p₀ := by simp [axisGap,p₀]
  have hT0pos : 0 < axisGap rho p₀ := hT0.symm ▸ hSpos
  have hL0 : axisLength rho p₀ = axisGap rho p₀ := by
    unfold axisLength
    have hZ : p₀.1^2*capMix rho p₀ = 0 := by simp [p₀]
    rw [hZ]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add,Real.sqrt_sq_eq_abs,
      abs_of_pos hT0pos]
  have hDen : axisLength rho p₀ ≠ 0 := hL0.symm ▸ hT0pos.ne'
  have hM0 : capMix rho p₀ = 0 := by
    change movingJointMixed rho (movingCap rho (0,k,k,k)) k (0,k,k) = 0
    rw [mixed_at_zero]
    ring
  refine ⟨hM.continuousAt.neg.div hL hDen, hT.div hL hDen, ?_, ?_⟩
  · simp [axisScaledMean,hM0]
  · simp [axisGapCoord,hL0,hT0pos.ne']

private abbrev MixedParam := ℝ × (ℝ × ℝ) × (ℝ × ℝ)

private def scaledRotatedMixed (rho k : ℝ) (p : MixedParam) : ℝ :=
  let ref : Param := (p.1,k,p.2.1)
  let sample : Param := (p.1,k,p.2.2)
  let u := axisScaledMean rho ref
  let v := axisGapCoord rho ref
  (-(capSep rho sample)) * u * v + capMix rho sample * ((p.1^2*u)^2-v^2)

private theorem scaled_rotation_extension {rho k r q : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) (hr : r ≠ 0) :
    let o : MixedParam := (0,(k,k),(r,q))
    ContinuousAt (scaledRotatedMixed rho k) o ∧
      scaledRotatedMixed rho k o =
        -(r*(rho*(q-k))*(-76+106*rho-72*rho^2)/(2*(1-rho)^2)) := by
  intro o
  obtain ⟨hU,hV,hU0,hV0⟩ := axis_coordinates hRho hk
  have hRef : Continuous (fun p : MixedParam => (p.1,k,p.2.1)) := by fun_prop
  have hSample : Continuous (fun p : MixedParam => (p.1,k,p.2.2)) := by fun_prop
  have hRefU : ContinuousAt (fun p : MixedParam => axisScaledMean rho (p.1,k,p.2.1)) o :=
    hU.comp_of_eq hRef.continuousAt rfl
  have hRefV : ContinuousAt (fun p : MixedParam => axisGapCoord rho (p.1,k,p.2.1)) o :=
    hV.comp_of_eq hRef.continuousAt rfl
  obtain ⟨_,hS,_,_⟩ := moving_joint_profile_smooth (w := k) (q := q) hRho hr
  have hM : ContDiffAt ℝ 3 (capMix rho) (0,k,r,q) := moving_joint_mixed_smooth hRho hr
  have hSS : ContinuousAt (fun p : MixedParam => capSep rho (p.1,k,p.2.2)) o :=
    hS.continuousAt.comp_of_eq hSample.continuousAt rfl
  have hMS : ContinuousAt (fun p : MixedParam => capMix rho (p.1,k,p.2.2)) o :=
    hM.continuousAt.comp_of_eq hSample.continuousAt rfl
  refine ⟨?_,?_⟩
  · exact ((hSS.neg.mul hRefU).mul hRefV).add
      (hMS.mul ((((continuous_fst.continuousAt.pow 2).mul hRefU).pow 2).sub (hRefV.pow 2)))
  · have hMix : capMix rho (0,k,r,q) =
        r*(rho*(q-k))*(-76+106*rho-72*rho^2)/(2*(1-rho)^2) := mixed_at_zero rho k r q
    dsimp only [scaledRotatedMixed,o]
    rw [hU0,hV0,hMix]
    ring

open WeightedCappedLimit QuarticDepthInfima SignedDirectionGain
open private coordinateMixed from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
open private moving_joint_mixed_exact from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile
open private jointSeparation_exact from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction

private def rotatedSeparation (rho k : ℝ) (p : MixedParam) : ℝ :=
  let ref : Param := (p.1,k,p.2.1)
  let sample : Param := (p.1,k,p.2.2)
  let u := p.1^2*axisScaledMean rho ref
  let v := axisGapCoord rho ref
  capSep rho sample*(v^2-u^2) - 4*(p.1^2*capMix rho sample)*u*v

private theorem actual_rotation_coefficients {rho k t : ℝ} {x z : ℝ × ℝ}
    (ht : 0 < t) (hRoot : anchorRadialNumerator rho = 0)
    (hCap : capAt rho (t,k) ∈ Ioo 0 1) (hDen : 1-t*k ≠ 0)
    (hr : 0 < z.1) (hz : depths (t,z) ∈ depthTriangle 1) :
    let H := lineHessian (normalizeCost 1 0 (t^5) (capAt rho (t,k))) (depths (t,z))
    let u := t^2*axisScaledMean rho (t,k,x)
    let v := axisGapCoord rho (t,k,x)
    let d := u • meanDirection + v • gapDirection
    let e := (-v) • meanDirection + u • gapDirection
    let C := (H gapDirection-H meanDirection)*u*v +
      coordinateMixed (normalizeCost 1 0 (t^5) (capAt rho (t,k))) (depths (t,z))*(u^2-v^2)
    d = movingJointDirection rho (capAt rho (t,k)) k (t,x) ∧
      H e - H d = rotatedSeparation rho k (t,x,z) ∧
      C = t^2*scaledRotatedMixed rho k (t,x,z) := by
  intro H u v d e C
  have hProduct : capAt rho (t,k)*(1-t*k) = rho := div_mul_cancel₀ _ hDen
  have hD : H meanDirection - H gapDirection = capSep rho (t,k,z) :=
    jointSeparation_exact hCap ht hr hz
  have hB : coordinateMixed (normalizeCost 1 0 (t^5) (capAt rho (t,k)))
      (depths (t,z)) = t^2*capMix rho (t,k,z) :=
    moving_joint_mixed_exact hCap hRoot hProduct ht hr hz
  have hEq (a b : ℝ) : H (a • meanDirection + b • gapDirection) =
      H meanDirection*a^2+2*(t^2*capMix rho (t,k,z))*a*b+H gapDirection*b^2 := by
    have h := recovery_basis_quadratic (w := t^5) ⟨hCap.1.le,hCap.2.le⟩ hz a b
    change H (a • meanDirection + b • gapDirection) =
      H meanDirection*a^2+2*coordinateMixed (normalizeCost 1 0 (t^5) (capAt rho (t,k)))
        (depths (t,z))*a*b+H gapDirection*b^2 at h
    rwa [hB] at h
  refine ⟨?_,?_,?_⟩
  · unfold d u v movingJointDirection axisScaledMean axisGapCoord
    congr 1
    dsimp only [axisLength,axisGap,capSep,capMix,capGain,movingCap,capAt]
    ring
  · unfold e d rotatedSeparation
    rw [hEq,hEq]
    dsimp only [Prod.fst,Prod.snd,u,v]
    rw [← hD]
    ring
  · unfold C
    rw [hB]
    unfold scaledRotatedMixed
    dsimp only [Prod.fst,Prod.snd,u,v]
    rw [← hD]
    ring

open MovingCapWeakGap.ContactJointDirection
open private directionDet directionDet_basis moving_pointwise_direction_excess from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactJointDirection

private def eigenvalueGap (rho : ℝ) (p : Param) : ℝ :=
  Real.sqrt ((capSep rho p)^2 + 4*(p.1^2*capMix rho p)^2)

private def normalizedReferenceExcess (rho k : ℝ) (p : MixedParam) : ℝ :=
  let ref : Param := (p.1,k,p.2.1)
  let sample : Param := (p.1,k,p.2.2)
  let contrast := axisScaledMean rho sample*axisGapCoord rho ref -
    axisGapCoord rho sample*axisScaledMean rho ref
  movingJointProfile rho sample-movingJointProfile rho ref +
    p.1^2*eigenvalueGap rho sample*contrast^2

private theorem exact_normalized_reference_excess
    {rho k t : ℝ} {x z : ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0) (ht : 0 < t)
    (hCap : capAt rho (t,k) ∈ Ioo 0 1) (hDen : 0 < 1-t*k)
    (hxR : 0 < x.1) (hzR : 0 < z.1)
    (hx : depths (t,x) ∈ depthTriangle 1) (hz : depths (t,z) ∈ depthTriangle 1)
    (hxSep : 0 < capSep rho (t,k,x)) (hzSep : 0 < capSep rho (t,k,z)) :
    let H := contactHessian rho (t,k)
    let d (a : ℝ × ℝ) := movingJointDirection rho (capAt rho (t,k)) k (t,a)
    (H (depths (t,z),d x)-H (depths (t,x),d x))/t^2 =
      normalizedReferenceExcess rho k (t,x,z) := by
  intro H d
  let c := capAt rho (t,k)
  have hProduct : c*(1-t*k) = rho := div_mul_cancel₀ _ hDen.ne'
  obtain ⟨hXUnit,hXVal,_⟩ := reduced_moving_exact hCap ht hDen hRho.2 hProduct hRoot hxR hx hxSep
  obtain ⟨_,hZVal,_⟩ := reduced_moving_exact hCap ht hDen hRho.2 hProduct hRoot hzR hz hzSep
  have hExcess := moving_pointwise_direction_excess hCap ht hDen hRho.2
    hProduct hRoot hzR hz hzSep hXUnit
  change H (depths (t,z),d x)-H (depths (t,z),d z) =
    eigenvalueGap rho (t,k,z)*(directionDet (d z) (d x))^2 at hExcess
  have hCoord (a : ℝ × ℝ) :
      d a = (t^2*axisScaledMean rho (t,k,a)) • meanDirection +
        axisGapCoord rho (t,k,a) • gapDirection := by
    unfold d movingJointDirection axisScaledMean axisGapCoord
    congr 1
    dsimp only [axisLength,axisGap,capSep,capMix,capGain,movingCap,capAt]
    ring
  have hDet : directionDet (d z) (d x) =
      t^2*(axisScaledMean rho (t,k,z)*axisGapCoord rho (t,k,x) -
        axisGapCoord rho (t,k,z)*axisScaledMean rho (t,k,x)) := by
    rw [hCoord z,hCoord x,directionDet_basis]
    ring
  rw [hDet] at hExcess
  change H (depths (t,z),d z) = diagonalCurvature c (1-t*k) +
    t^2*reducedMovingProfile rho c k (t,z) at hZVal
  change H (depths (t,x),d x) = diagonalCurvature c (1-t*k) +
    t^2*reducedMovingProfile rho c k (t,x) at hXVal
  apply (div_eq_iff (pow_ne_zero 2 ht.ne')).2
  unfold normalizedReferenceExcess
  dsimp only [movingJointProfile,movingCap,Prod.fst,Prod.snd]
  change H (depths (t,z),d x) - H (depths (t,x),d x) =
    (reducedMovingProfile rho c k (t,z)-reducedMovingProfile rho c k (t,x) +
      t^2*eigenvalueGap rho (t,k,z)*
        (axisScaledMean rho (t,k,z)*axisGapCoord rho (t,k,x) -
          axisGapCoord rho (t,k,z)*axisScaledMean rho (t,k,x))^2)*t^2
  linear_combination hExcess+hZVal-hXVal

private theorem axis_coordinate_continuous_at_zero {rho k r q : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hr : r ≠ 0) :
    ContinuousAt (axisScaledMean rho) (0,k,r,q) ∧
      ContinuousAt (axisGapCoord rho) (0,k,r,q) := by
  let p₀ : Param := (0,k,r,q)
  obtain ⟨_,hS,hSpos,hE⟩ := moving_joint_profile_smooth (w := k) (q := q) hRho hr
  have hM : ContDiffAt ℝ 3 (capMix rho) p₀ := moving_joint_mixed_smooth hRho hr
  have hT : ContinuousAt (axisGap rho) p₀ := by
    unfold axisGap
    exact hS.continuousAt.add ((continuous_fst.continuousAt.pow 4).mul hE.continuousAt)
  have hLen : ContinuousAt (axisLength rho) p₀ := by
    unfold axisLength
    exact Real.continuous_sqrt.continuousAt.comp
      ((((continuous_fst.continuousAt.pow 2).mul hM.continuousAt).pow 2).add (hT.pow 2))
  have hTpos : 0 < axisGap rho p₀ := by
    simpa [axisGap,p₀,capSep] using hSpos
  have hLen0 : axisLength rho p₀ = axisGap rho p₀ := by
    change Real.sqrt ((0^2*capMix rho p₀)^2+(axisGap rho p₀)^2) = _
    simp [Real.sqrt_sq_eq_abs,abs_of_pos hTpos]
  have hDen : axisLength rho p₀ ≠ 0 := hLen0.symm ▸ hTpos.ne'
  exact ⟨hM.continuousAt.neg.div hLen hDen,hT.div hLen hDen⟩

private theorem normalized_excess_extension {rho k r q : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) (hr : r ≠ 0) :
    let o : MixedParam := (0,(k,k),(r,q))
    ContinuousAt (normalizedReferenceExcess rho k) o ∧
    normalizedReferenceExcess rho k o =
      (r^2-k^2)*anchorScaleCoefficient rho 1 +
        (q-k)^2*radialCoefficient rho rho 1 +
        leadingGap rho 1/r^3-leadingGap rho 1/k^3 := by
  intro o
  let ref (p : MixedParam) : Param := (p.1,k,p.2.1)
  let sample (p : MixedParam) : Param := (p.1,k,p.2.2)
  have hRef : Continuous ref := by unfold ref; fun_prop
  have hSample : Continuous sample := by unfold sample; fun_prop
  obtain ⟨hPR,_,_,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk
  obtain ⟨hPS,hSS,_,_⟩ := moving_joint_profile_smooth (w := k) (q := q) hRho hr
  obtain ⟨hUR,hVR⟩ := axis_coordinate_continuous_at_zero (k := k) (q := k) hRho hk
  obtain ⟨hUS,hVS⟩ := axis_coordinate_continuous_at_zero (k := k) (q := q) hRho hr
  have hM : ContDiffAt ℝ 3 (capMix rho) (0,k,r,q) := moving_joint_mixed_smooth hRho hr
  have hGap : ContinuousAt (eigenvalueGap rho) (0,k,r,q) := by
    unfold eigenvalueGap
    exact Real.continuous_sqrt.continuousAt.comp ((hSS.continuousAt.pow 2).add
      (continuousAt_const.mul (((continuous_fst.continuousAt.pow 2).mul hM.continuousAt).pow 2)))
  have hContrast : ContinuousAt (fun p =>
      axisScaledMean rho (sample p)*axisGapCoord rho (ref p) -
        axisGapCoord rho (sample p)*axisScaledMean rho (ref p)) o :=
    ((hUS.comp_of_eq hSample.continuousAt rfl).mul
      (hVR.comp_of_eq hRef.continuousAt rfl)).sub
        ((hVS.comp_of_eq hSample.continuousAt rfl).mul (hUR.comp_of_eq hRef.continuousAt rfl))
  refine ⟨?_,?_⟩
  · exact ((hPS.continuousAt.comp_of_eq hSample.continuousAt rfl).sub
      (hPR.continuousAt.comp_of_eq hRef.continuousAt rfl)).add
      (((continuous_fst.continuousAt.pow 2).mul
        (hGap.comp_of_eq hSample.continuousAt rfl)).mul (hContrast.pow 2))
  · dsimp only [normalizedReferenceExcess,o]
    rw [moving_joint_profile_zero hRho,moving_joint_profile_zero hRho]
    ring

private theorem rotated_separation_extension {rho k r q : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) (hr : r ≠ 0) :
    let o : MixedParam := (0,(k,k),(r,q))
    ContinuousAt (rotatedSeparation rho k) o ∧
      rotatedSeparation rho k o = jointSeparation rho (0,k,k) := by
  intro o
  let ref (p : MixedParam) : Param := (p.1,k,p.2.1)
  let sample (p : MixedParam) : Param := (p.1,k,p.2.2)
  have hRef : Continuous ref := by unfold ref; fun_prop
  have hSample : Continuous sample := by unfold sample; fun_prop
  obtain ⟨hUR,hVR,_,hV0⟩ := axis_coordinates hRho hk
  obtain ⟨_,hS,_,_⟩ := moving_joint_profile_smooth (w := k) (q := q) hRho hr
  have hM : ContDiffAt ℝ 3 (capMix rho) (0,k,r,q) := moving_joint_mixed_smooth hRho hr
  have ht : ContinuousAt (fun p : MixedParam => p.1^2) o := continuous_fst.continuousAt.pow 2
  have hu := ht.mul (hUR.comp_of_eq hRef.continuousAt rfl)
  have hv := hVR.comp_of_eq hRef.continuousAt (show ref o = (0,k,k,k) from rfl)
  have hs := hS.continuousAt.comp_of_eq hSample.continuousAt (show sample o = (0,k,r,q) from rfl)
  have hm := ht.mul (hM.continuousAt.comp_of_eq hSample.continuousAt rfl)
  refine ⟨?_,?_⟩
  · exact (hs.mul ((hv.pow 2).sub (hu.pow 2))).sub
      ((((continuousAt_const (y := (4 : ℝ))).mul hm).mul hu).mul hv)
  · dsimp only [rotatedSeparation,o]
    rw [hV0]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul,mul_zero,one_pow,sub_zero,mul_one]
    exact separation_at_zero hRho.2

open MeasureTheory
open MovingCapWeakGap.ContactSignedDensity
open private restoredDepth from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSignedDensity

private theorem raw_slice_matches_quadratic
    {rho k t ε : ℝ} {x z : ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0) (ht : 0 < t)
    (hCap : capAt rho (t,k) ∈ Ioo 0 1) (hDen : 0 < 1-t*k)
    (hxR : 0 < x.1) (hzR : 0 < z.1)
    (hx : depths (t,x) ∈ depthTriangle 1) (hz : depths (t,z) ∈ depthTriangle 1)
    (hxSep : 0 < capSep rho (t,k,x)) (hzSep : 0 < capSep rho (t,k,z)) :
    let H := contactHessian rho (t,k)
    let d := movingJointDirection rho (capAt rho (t,k)) k (t,x)
    let L := H (depths (t,x),d) + ε*t^2
    let gate := contactSamples H d L
    let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
    let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
    (fun b => (z,b)) ⁻¹' ((plus \ minus) ∪ (minus \ plus)) =
      quadraticSliceDisagreement (ε-normalizedReferenceExcess rho k (t,x,z))
        (rotatedSeparation rho k (t,x,z)) (scaledRotatedMixed rho k (t,x,z)) t := by
  intro H d L gate plus minus
  let Q := H (depths (t,x),d)
  let c := capAt rho (t,k)
  let u := t^2*axisScaledMean rho (t,k,x)
  let v := axisGapCoord rho (t,k,x)
  let e := (-v) • meanDirection + u • gapDirection
  let norm := normalizedReferenceExcess rho k (t,x,z)
  let diag := rotatedSeparation rho k (t,x,z)
  let mix := scaledRotatedMixed rho k (t,x,z)
  have ⟨hd,hSep,hMixed⟩ := actual_rotation_coefficients (x := x) ht hRoot hCap hDen.ne' hzR hz
  change u • meanDirection + v • gapDirection = d at hd
  rw [hd] at hSep
  change H (depths (t,z),e) - H (depths (t,z),d) = diag at hSep
  have hNorm : H (depths (t,z),d) = Q+t^2*norm := by
    have hEq := exact_normalized_reference_excess hRho hRoot ht hCap hDen
      hxR hzR hx hz hxSep hzSep
    change (H (depths (t,z),d)-Q)/t^2 = norm at hEq
    have h := (div_eq_iff (pow_ne_zero 2 ht.ne')).mp hEq
    linarith only [h,mul_comm norm (t^2)]
  have hRestored : restoredDepth t z = depths (t,z) := by
    apply Prod.ext <;> dsimp [restoredDepth,depths] <;> ring
  ext b
  by_cases hb : |t*b| < 1
  · have h := exact_reflected_slice (u := u) (v := v)
      (show c ∈ Icc 0 1 from ⟨hCap.1.le,hCap.2.le⟩) hz hb
    dsimp only at h
    rw [hd] at h
    change
      H (depths (t,z),angleDirection d (Real.arcsin (t*b))) =
        H (depths (t,z),d)+(H (depths (t,z),e)-H (depths (t,z),d))*(t*b)^2 +
          2*t*b*Real.sqrt (1-(t*b)^2)*_ ∧
      H (depths (t,z),angleDirection d (Real.pi-Real.arcsin (t*b))) =
        H (depths (t,z),d)+(H (depths (t,z),e)-H (depths (t,z),d))*(t*b)^2 -
          2*t*b*Real.sqrt (1-(t*b)^2)*_ at h
    rw [hSep,hMixed,hNorm] at h
    have hScale : 0 < t^2 := sq_pos_of_pos ht
    let odd := 2*t*b*Real.sqrt (1-(t*b)^2)*mix
    have hP : (z,b) ∈ plus ↔ diag*b^2+odd < ε-norm := by
      change (|t*b| < 1 ∧
        (restoredDepth t z,Real.arcsin (t*b)) ∈ gate) ↔ _
      simp only [gate,contactSamples,mem_ofPred_eq,hRestored,hz,hb,true_and]
      rw [h.1]
      unfold L odd
      change Q + t^2*norm + diag*(t*b)^2 + 2*t*b*Real.sqrt (1-(t*b)^2)*(t^2*mix) <
        Q+ε*t^2 ↔ _
      have he : Q+t^2*norm+diag*(t*b)^2+2*t*b*Real.sqrt (1-(t*b)^2)*(t^2*mix) =
          Q+t^2*(norm+(diag*b^2+2*t*b*Real.sqrt (1-(t*b)^2)*mix)) := by ring
      rw [he]
      have hco : (Q+t^2*(norm+(diag*b^2+2*t*b*Real.sqrt (1-(t*b)^2)*mix)) <
          Q+ε*t^2) ↔ norm+(diag*b^2+2*t*b*Real.sqrt (1-(t*b)^2)*mix) < ε := by
        rw [add_lt_add_iff_left, mul_comm ε, mul_lt_mul_iff_right₀ hScale]
      rw [hco]
      constructor <;> intro hh <;> linarith only [hh]
    have hM : (z,b) ∈ minus ↔ diag*b^2-odd < ε-norm := by
      change (|t*b| < 1 ∧
        (restoredDepth t z,Real.pi-Real.arcsin (t*b)) ∈ gate) ↔ _
      simp only [gate,contactSamples,mem_ofPred_eq,hRestored,hz,hb,true_and]
      rw [h.2]
      unfold L odd
      change Q + t^2*norm + diag*(t*b)^2 - 2*t*b*Real.sqrt (1-(t*b)^2)*(t^2*mix) <
        Q+ε*t^2 ↔ _
      have he : Q+t^2*norm+diag*(t*b)^2-2*t*b*Real.sqrt (1-(t*b)^2)*(t^2*mix) =
          Q+t^2*(norm+(diag*b^2-2*t*b*Real.sqrt (1-(t*b)^2)*mix)) := by ring
      rw [he]
      have hco : (Q+t^2*(norm+(diag*b^2-2*t*b*Real.sqrt (1-(t*b)^2)*mix)) <
          Q+ε*t^2) ↔ norm+(diag*b^2-2*t*b*Real.sqrt (1-(t*b)^2)*mix) < ε := by
        rw [add_lt_add_iff_left, mul_comm ε, mul_lt_mul_iff_right₀ hScale]
      rw [hco]
      constructor <;> intro hh <;> linarith only [hh]
    change ((z,b) ∈ plus ∧ (z,b) ∉ minus) ∨ ((z,b) ∈ minus ∧ (z,b) ∉ plus) ↔ _
    simp only [quadraticSliceDisagreement,mem_union,Set.mem_sdiff,mem_ofPred_eq,hP,hM,
      hb,true_and,norm,diag,mix,odd]
  · change ((z,b) ∈ plus ∧ (z,b) ∉ minus) ∨ ((z,b) ∈ minus ∧ (z,b) ∉ plus) ↔ _
    have hP : (z,b) ∉ plus := fun h => hb h.1
    have hM : (z,b) ∉ minus := fun h => hb h.1
    simp only [quadraticSliceDisagreement,mem_union,Set.mem_sdiff,mem_ofPred_eq,hP,hM,hb,
      false_and,or_self]

private theorem interior_band_patch
    {rho k ε : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : 0 < k)
    (hD : 0 < radialCoefficient rho rho 1) (hε : 0 < ε) :
    let G := jointSeparation rho (0,k,k)
    ∃ q > k, ∃ m > 0, ∃ R > 0,
      ∀ t : ℝ, |t| < R →
        ∀ x ∈ Metric.ball (k,k) R,
        ∀ z ∈ Metric.ball (k,q) R,
          0 < z.1 ∧ z.1 < z.2 ∧
          ε/8 < normalizedReferenceExcess rho k (t,x,z) ∧
          normalizedReferenceExcess rho k (t,x,z) < ε/2 ∧
          G/2 < rotatedSeparation rho k (t,x,z) ∧
          rotatedSeparation rho k (t,x,z) < 2*G ∧
          m/2 < scaledRotatedMixed rho k (t,x,z) ∧
          scaledRotatedMixed rho k (t,x,z) < 2*m := by
  intro G
  let d := radialCoefficient rho rho 1
  let q := k+Real.sqrt (ε/(4*d))
  have hRad : 0 < ε/(4*d) := div_pos hε (by positivity)
  have hQ : k < q := lt_add_of_pos_right _ (Real.sqrt_pos_of_pos hRad)
  let o : MixedParam := (0,(k,k),(k,q))
  let m := scaledRotatedMixed rho k o
  obtain ⟨hNC,hN0⟩ := normalized_excess_extension (q := q) hRho hk.ne' hk.ne'
  obtain ⟨hSC,hS0⟩ := rotated_separation_extension (q := q) hRho hk.ne' hk.ne'
  obtain ⟨hMC,hM0⟩ := scaled_rotation_extension (q := q) hRho hk.ne' hk.ne'
  have hMPos : 0 < m := by
    change 0 < scaledRotatedMixed rho k o
    rw [hM0]
    have hP : -76+106*rho-72*rho^2 < 0 := by
      nlinarith only [sq_nonneg (rho-(53:ℝ)/72)]
    exact neg_pos.mpr
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
        (mul_pos hk (mul_pos hRho.1 (sub_pos.mpr hQ))) hP) (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hRho.2))))
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hG
  have hE0 : normalizedReferenceExcess rho k o = ε/4 := by
    rw [hN0]
    have hDiff : (q-k)^2 = ε/(4*d) := by
      dsimp [q]
      rw [add_sub_cancel_left,Real.sq_sqrt hRad.le]
    change (k^2-k^2)*anchorScaleCoefficient rho 1 + (q-k)^2*d +
      leadingGap rho 1/k^3-leadingGap rho 1/k^3 = ε/4
    rw [hDiff]
    have hd : d ≠ 0 := hD.ne'
    simp only [sub_self,zero_mul,zero_add,add_sub_cancel_right]
    field_simp [hd]
  have hDepth : ∀ᶠ p in 𝓝 o, 0 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 := by
    have hr : ContinuousAt (fun p : MixedParam => p.2.2.1) o := by fun_prop
    have hq : ContinuousAt (fun p : MixedParam => p.2.2.2) o := by fun_prop
    exact (hr.eventually (Ioi_mem_nhds hk)).and (hr.eventually_lt hq hQ)
  have hNearE := hNC.eventually
    (Ioo_mem_nhds (show ε/8 < normalizedReferenceExcess rho k o by rw [hE0]; linarith)
      (show normalizedReferenceExcess rho k o < ε/2 by rw [hE0]; linarith))
  have hNearS := hSC.eventually
    (Ioo_mem_nhds (show G/2 < rotatedSeparation rho k o by rw [hS0]; exact half_lt_self hG)
      (show rotatedSeparation rho k o < 2*G by rw [hS0]; change G < 2*G; linarith))
  have hNearM := hMC.eventually
    (Ioo_mem_nhds (show m/2 < scaledRotatedMixed rho k o from half_lt_self hMPos)
      (show scaledRotatedMixed rho k o < 2*m by change m < 2*m; linarith))
  obtain ⟨R,hR,hBox⟩ := Metric.eventually_nhds_iff_ball.mp
    (hDepth.and (hNearE.and (hNearS.and hNearM)))
  refine ⟨q,hQ,m,hMPos,R,hR,?_⟩
  intro t ht x hx z hz
  have hIn : (t,x,z) ∈ Metric.ball o R := by
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
    exact max_lt (by simpa [o,Real.dist_eq] using ht)
      (max_lt (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hz))
  obtain ⟨⟨hr,hord⟩,⟨hElo,hEhi⟩,⟨hSlo,hShi⟩,⟨hMlo,hMhi⟩⟩ := hBox (t,x,z) hIn
  exact ⟨hr,hord,hElo,hEhi,hSlo,hShi,hMlo,hMhi⟩

private theorem uniform_slice_lower {ε G m : ℝ} (hε : 0 < ε) (hG : 0 < G) (hm : 0 < m) :
    ∃ τ > 0, ∀ t ∈ Ioo 0 τ, ∀ {a d c : ℝ},
      ε/2 < a → a < ε → G/2 < d → d < 2*G → m/2 < c → c < 2*m →
      ENNReal.ofReal (m/(20*G)*t) ≤
        (volume : Measure ℝ) (quadraticSliceDisagreement a d c t) := by
  let bMin := Real.sqrt (ε/(4*G))
  let bMax := Real.sqrt (2*ε/G)
  have hMin : 0 < bMin := Real.sqrt_pos_of_pos (div_pos hε (by positivity))
  have hMax : 0 < bMax := Real.sqrt_pos_of_pos (div_pos (by positivity) hG)
  let τ := min (5*G*bMin/(4*m)) (1/(3*bMax))
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  refine ⟨τ,hτ,?_⟩
  intro t ht a d c ha ha' hd hd' hc hc'
  have ht0 := ht.1
  have hd0 : 0 < d := (half_pos hG).trans hd
  have hc0 : 0 < c := (half_pos hm).trans hc
  have ha0 : 0 < a := (half_pos hε).trans ha
  let b := Real.sqrt (a/d)
  have hB : 0 < b := Real.sqrt_pos_of_pos (div_pos ha0 hd0)
  have hbSq : b^2 = a/d := Real.sq_sqrt (div_nonneg ha0.le hd0.le)
  have hroot : d*b^2 = a := by rw [hbSq,mul_div_cancel₀ _ hd0.ne']
  have hLo : bMin < b := by
    unfold bMin b
    apply Real.sqrt_lt_sqrt (by positivity)
    apply (div_lt_div_iff₀ (by positivity) hd0).2
    have hlo := mul_lt_mul_of_pos_left hd' hε
    have hhi := mul_lt_mul_of_pos_left ha (show 0 < 4*G by positivity)
    linarith only [hlo,hhi]
  have hHi : b < bMax := by
    unfold b bMax
    apply Real.sqrt_lt_sqrt (by positivity)
    apply (div_lt_div_iff₀ hd0 hG).2
    have hlo := mul_lt_mul_of_pos_right ha' hG
    have hhi := mul_lt_mul_of_pos_left hd (show 0 < 2*ε by positivity)
    linarith only [hlo,hhi]
  have hRatioHi : c/(10*d) ≤ 2*m/(5*G) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hlo := mul_lt_mul_of_pos_right hc' (show 0 < 5*G by positivity)
    have hhi := mul_lt_mul_of_pos_left hd (show 0 < 20*m by positivity)
    linarith only [hlo,hhi]
  have hRatioLo : m/(20*G) ≤ c/(5*d) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hlo := mul_lt_mul_of_pos_left hd' (show 0 < 5*m by positivity)
    have hhi := mul_lt_mul_of_pos_right hc (show 0 < 20*G by positivity)
    linarith only [hlo,hhi]
  have hWidth : |c|/(10*d)*t ≤ b/2 := by
    rw [abs_of_pos hc0]
    have hMul := mul_le_mul_of_nonneg_right hRatioHi ht0.le
    have hTime : t < 5*G*bMin/(4*m) := ht.2.trans_le (min_le_left _ _)
    have hSmall := mul_lt_mul_of_pos_left hTime (show 0 < 2*m/(5*G) by positivity)
    have hEq : (2*m/(5*G))*(5*G*bMin/(4*m)) = bMin/2 := by
      field_simp [hG.ne',hm.ne']
      ring
    rw [hEq] at hSmall
    exact hMul.trans ((hSmall.trans (show bMin/2 < b/2 by linarith only [hLo])).le)
  have hChart : t*(3*b/2) ≤ 1/2 := by
    have hTime : t < 1/(3*bMax) := ht.2.trans_le (min_le_right _ _)
    have hOne : (1/(3*bMax))*(3*bMax/2) = 1/2 := by
      field_simp [hMax.ne']
    calc
      t*(3*b/2) ≤ t*(3*bMax/2) := by gcongr
      _ ≤ (1/(3*bMax))*(3*bMax/2) := by gcongr
      _ = 1/2 := hOne
  have hL := (reflected_quadratic_slice_bounds hd0 ht0.le).2 b hc0.ne' ht0 hB hroot hWidth hChart
  exact (ENNReal.ofReal_le_ofReal (by
    rw [abs_of_pos hc0]
    exact mul_le_mul_of_nonneg_right hRatioLo ht0.le)).trans hL

private theorem nearby_scaled_depth_geometry {rho k r q : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hr : 0 < r) :
    ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (0,(r,q)),
      0 < p.2.1 ∧ p.1*(p.2.1+p.2.2) < 1 ∧ 0 < capSep rho (p.1,k,p.2) := by
  let lift (p : ℝ × (ℝ × ℝ)) : Param := (p.1,k,p.2)
  have hlift : Continuous lift := by unfold lift; fun_prop
  obtain ⟨_,hS,hSPos,_⟩ := moving_joint_profile_smooth (w := k) (q := q) hRho hr.ne'
  have hBase : lift (0,(r,q)) = (0,k,r,q) := rfl
  have hc : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => capSep rho (lift p)) (0,(r,q)) :=
    hS.continuousAt.comp_of_eq hlift.continuousAt hBase
  have ht : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => p.1*(p.2.1+p.2.2)) (0,(r,q)) :=
    by fun_prop
  exact ((continuous_fst.comp continuous_snd).continuousAt.eventually (Ioi_mem_nhds hr)).and
    ((ht.eventually (Iio_mem_nhds (by simp : (0:ℝ)*(r+q) < 1))).and
      (hc.eventually (Ioi_mem_nhds hSPos)))

private theorem central_coefficient_window {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    let G := jointSeparation rho (0,k,k)
    ∃ R > 0, ∀ t : ℝ, |t| < R →
      ∀ x ∈ Metric.ball (k,k) R, ∀ z ∈ Metric.ball (k,k) R,
        G/2 < rotatedSeparation rho k (t,x,z) ∧ |scaledRotatedMixed rho k (t,x,z)| < 1 := by
  intro G
  let o : MixedParam := (0,(k,k),(k,k))
  obtain ⟨hSC,hS0⟩ := rotated_separation_extension (q := k) hRho hk.ne' hk.ne'
  obtain ⟨hMC,hM0⟩ := scaled_rotation_extension (q := k) hRho hk.ne' hk.ne'
  have hG : 0 < G := by
    obtain ⟨_,_,hP,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hP
  have hS := hSC.eventually
    (Ioi_mem_nhds (show G/2 < rotatedSeparation rho k o by rw [hS0]; exact half_lt_self hG))
  have hM := hMC.abs.eventually
    (Iio_mem_nhds (show |scaledRotatedMixed rho k o| < 1 by rw [hM0]; simp))
  obtain ⟨R,hR,hBox⟩ := Metric.eventually_nhds_iff_ball.mp (hS.and hM)
  refine ⟨R,hR,?_⟩
  intro t ht x hx z hz
  have hIn : (t,x,z) ∈ Metric.ball o R := by
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
    exact max_lt (by simpa [o,Real.dist_eq] using ht)
      (max_lt (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hz))
  exact hBox (t,x,z) hIn

private theorem scaledDepth_of_restored {t : ℝ} (ht : t ≠ 0) (z : ℝ × ℝ) :
    scaledDepth t (restoredDepth t z) = z := by
  apply Prod.ext <;> dsimp [restoredDepth,scaledDepth] <;> field_simp [ht] <;> ring

open private contactSamples_measurable measure_branch_gate from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSignedDensity
open private angleDirection_unit from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

private theorem measured_scaled_gate_support
    {rho k t ε α R : ℝ} {x : ℝ × ℝ}
    (ht : 0 < t) (hCap : capAt rho (t,k) ∈ Icc 0 1)
    (hd : euclideanSquare (movingJointDirection rho (capAt rho (t,k)) k (t,x)) = 1)
    (hε : ε < α) :
    let H := contactHessian rho (t,k)
    let Q := contactInfimum rho (t,k)
    let d := movingJointDirection rho (capAt rho (t,k)) k (t,x)
    H (depths (t,x),d) = Q →
    (∀ y ∈ cappedUnitDirections, H y < Q+α*t^2 →
      scaledDepth t y.1 ∈ Metric.ball (k,k) R) →
    let gate := contactSamples H d (Q+ε*t^2)
    let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
    let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
    let event := (plus \ minus) ∪ (minus \ plus)
    MeasurableSet event ∧
      (∀ z ∉ Metric.ball (k,k) R, (fun b => (z,b)) ⁻¹' event = ∅) := by
  intro H Q d hEq hLoc gate plus minus event
  have hGate : MeasurableSet gate :=
    contactSamples_measurable rho (Q+ε*t^2) (t,k) d hCap
  have hPlus : MeasurableSet plus := measure_branch_gate t (by fun_prop) hGate
  have hMinus : MeasurableSet minus := measure_branch_gate t (by fun_prop) hGate
  refine ⟨(hPlus.diff hMinus).union (hMinus.diff hPlus),?_⟩
  intro z hz
  apply eq_empty_iff_forall_notMem.mpr
  intro b hb
  have hLocAt (θ : ℝ) (h : (restoredDepth t z, θ) ∈ gate) : z ∈ Metric.ball (k,k) R := by
    have hD : restoredDepth t z ∈ depthTriangle 1 := h.1
    have hH : H (restoredDepth t z,angleDirection d θ) < Q+ε*t^2 := h.2
    have hCapSample : (restoredDepth t z,angleDirection d θ) ∈ cappedUnitDirections :=
      ⟨hD,angleDirection_unit hd θ⟩
    have hScale := mul_lt_mul_of_pos_right hε (sq_pos_of_pos ht)
    have h' := hLoc _ hCapSample (hH.trans (by linarith only [hScale]))
    rw [scaledDepth_of_restored ht.ne'] at h'
    exact h'
  change ((z,b) ∈ plus ∧ (z,b) ∉ minus) ∨ ((z,b) ∈ minus ∧ (z,b) ∉ plus) at hb
  rcases hb with ⟨hYes,_⟩ | ⟨hYes,_⟩
  · exact hz (hLocAt _ hYes.2)
  · exact hz (hLocAt _ hYes.2)

open MovingCapWeakGap.ContactMultiplier

private theorem quantitative_contact_disagreement {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H (t : ℝ) := contactHessian rho (t,k)
    let Q (t : ℝ) := contactInfimum rho (t,k)
    ∃ β > 0, ∀ ε ∈ Ioo 0 β, ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ cappedUnitDirections, H t y = Q t ∧
        let gate := contactSamples (H t) y.2 (Q t+ε*t^2)
        let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
        let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
        let event := (plus \ minus) ∪ (minus \ plus)
        ENNReal.ofReal (C₁*t) ≤ (volume : Measure ((ℝ × ℝ) × ℝ)) event ∧
          (volume : Measure ((ℝ × ℝ) × ℝ)) event ≤ ENNReal.ofReal (C₂*t) := by
  intro k H Q
  obtain ⟨hRho,_,_,hD,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  let G := jointSeparation rho (0,k,k)
  have hG : 0 < G := by
    obtain ⟨_,_,hpos,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hpos
  obtain ⟨R₀,hR₀,hCentral⟩ := central_coefficient_window hRho hk
  obtain ⟨R₁,hR₁,hGeom⟩ := Metric.eventually_nhds_iff_ball.mp
    (nearby_scaled_depth_geometry (q := k) (k := k) hRho hk)
  let R := min R₀ R₁
  have hR : 0 < R := lt_min hR₀ hR₁
  have hR0le : R ≤ R₀ := min_le_left _ _
  have hR1le : R ≤ R₁ := min_le_right _ _
  obtain ⟨β,hβ,hLoc⟩ := moving_sublevels_localize_proportional hRoot R hR
  obtain ⟨_,_,_,_,_,hAttain,_⟩ := moving_cap_contact_multiplier hRoot
  refine ⟨β,hβ,?_⟩
  intro ε hε
  obtain ⟨q,hq,m,hm,S₀,hS₀,hPatch⟩ := interior_band_patch hRho hk hD hε.1
  obtain ⟨S₁,hS₁,hPatchGeom⟩ := Metric.eventually_nhds_iff_ball.mp
    (nearby_scaled_depth_geometry (q := q) (k := k) hRho hk)
  let S := min S₀ S₁
  have hS : 0 < S := lt_min hS₀ hS₁
  have hS0le : S ≤ S₀ := min_le_left _ _
  have hS1le : S ≤ S₁ := min_le_right _ _
  obtain ⟨τ,hτ,hLower⟩ := uniform_slice_lower hε.1 hG hm
  obtain ⟨α,hα,hLocPatch⟩ := moving_sublevels_localize_proportional hRoot S₀ hS₀
  let V : Set (ℝ × ℝ) := Metric.ball (k,k) R
  let U : Set (ℝ × ℝ) := Metric.ball (k,q) S
  let μ : Measure (ℝ × ℝ) := volume
  have hUp : 0 < μ U := Metric.measure_ball_pos μ _ hS
  have hVp : 0 < μ V := Metric.measure_ball_pos μ _ hR
  have hUf : μ U ≠ ⊤ := measure_ball_ne_top
  have hVf : μ V ≠ ⊤ := measure_ball_ne_top
  let lower := m/(20*G)
  let upper := 16/G
  have hLowerPos : 0 < lower := by dsimp [lower]; positivity
  have hUpperPos : 0 < upper := by dsimp [upper]; positivity
  have hRealUp : 0 < (μ U).toReal := ENNReal.toReal_pos hUp.ne' hUf
  have hRealVp : 0 < (μ V).toReal := ENNReal.toReal_pos hVp.ne' hVf
  refine ⟨lower*(μ U).toReal,mul_pos hLowerPos hRealUp,
    upper*(μ V).toReal,mul_pos hUpperPos hRealVp,?_⟩
  let F := 𝓝[>] (0 : ℝ)
  have hPath : Tendsto (fun t : ℝ => (t,k)) F (𝓝 ((0,k) : ℝ × ℝ)) :=
    (show ContinuousAt (fun t : ℝ => (t,k)) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hSmall : ∀ᶠ t in F, |t| < min (min R S) τ := by
    have hp : 0 < min (min R S) τ := lt_min (lt_min hR hS) hτ
    have hcont : ContinuousAt (fun t : ℝ => |t|) 0 := continuous_abs.continuousAt
    apply mem_nhdsWithin_of_mem_nhds
    exact hcont.eventually (Iio_mem_nhds (by simpa using hp))
  filter_upwards [hPos,hSmall,hPath.eventually (capAt_admissible hRho),
    hPath.eventually hAttain,hPath.eventually hLoc,hPath.eventually hLocPatch] with
    t ht hSmall hCap hAttain hLoc hLocPatch
  have htR : |t| < R := hSmall.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htS : |t| < S := hSmall.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have htτ : t < τ := (le_abs_self _).trans_lt (hSmall.trans_le (min_le_right _ _))
  have hT := sq_pos_of_pos ht
  obtain ⟨y,hy,hyQ,_⟩ := hAttain ht
  change H t y = Q t at hyQ
  let x := scaledDepth t y.1
  have hx : x ∈ V := hLoc ht y hy (by
    change H t y < Q t+β*t^2
    rw [hyQ]
    exact lt_add_of_pos_right _ (mul_pos hβ hT))
  have hxPatch : x ∈ Metric.ball (k,k) S₀ := hLocPatch ht y hy (by
    change H t y < Q t+α*t^2
    rw [hyQ]
    exact lt_add_of_pos_right _ (mul_pos hα hT))
  have hOriginal : depths (t,x) = y.1 := scaledDepth_inverse ht.ne' y.1
  have hxFeasible : depths (t,x) ∈ depthTriangle 1 := by rw [hOriginal]; exact hy.1
  have hGeomAt (z : ℝ × ℝ) (hz : z ∈ V) :
      0 < z.1 ∧ t*(z.1+z.2) < 1 ∧ 0 < capSep rho (t,k,z) := by
    have hp : (t,z) ∈ Metric.ball ((0,(k,k)) : ℝ × (ℝ × ℝ)) R₁ := by
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero]
      exact max_lt (htR.trans_le hR1le) ((Metric.mem_ball.mp hz).trans_le hR1le)
    exact hGeom (t,z) hp
  obtain ⟨hxR,_,hxSep⟩ := hGeomAt x hx
  let d := movingJointDirection rho (capAt rho (t,k)) k (t,x)
  have hProduct : capAt rho (t,k)*(1-t*k) = rho := div_mul_cancel₀ _ hCap.2.ne'
  obtain ⟨hd,hdVal,hdMin⟩ := reduced_moving_exact hCap.1 ht hCap.2 hRho.2
    hProduct hRoot hxR hxFeasible hxSep
  have hQ : H t (depths (t,x),d) = Q t := by
    apply le_antisymm
    · have hMin := (hdMin y.2 hy.2).1
      change H t (depths (t,x),d) = _ at hdVal
      rw [← hdVal] at hMin
      change H t (depths (t,x),d) ≤ H t (depths (t,x),y.2) at hMin
      rw [hOriginal] at hMin
      rw [hOriginal]
      exact hMin.trans_eq hyQ
    · exact csInf_le (hessian_bddBelow hRoot hCap.1 ht) ⟨_,⟨hxFeasible,hd⟩,rfl⟩
  let gate := contactSamples (H t) d (Q t+ε*t^2)
  let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
  let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
  let event := (plus \ minus) ∪ (minus \ plus)
  let ν : Measure ℝ := volume
  have hCC : capAt rho (t,k) ∈ Icc 0 1 := ⟨hCap.1.1.le,hCap.1.2.le⟩
  obtain ⟨hMeasure,hSupport⟩ := measured_scaled_gate_support ht hCC hd hε.2 hQ (hLoc ht)
  have hBelow (z : ℝ × ℝ) (hz : z ∈ U) :
      ENNReal.ofReal (lower*t) ≤ ν ((fun b => (z,b)) ⁻¹' event) := by
    obtain ⟨hr,hord,_,hEnergy,hSepLow,hSepHigh,hMixLow,hMixHigh⟩ :=
      hPatch t (htS.trans_le hS0le) x hxPatch _ (Metric.ball_subset_ball hS0le hz)
    have hp : (t,z) ∈ Metric.ball ((0,(k,q)) : ℝ × (ℝ × ℝ)) S₁ := by
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero]
      exact max_lt (htS.trans_le hS1le) ((Metric.mem_ball.mp hz).trans_le hS1le)
    obtain ⟨_,hzDepth,hzSep⟩ := hPatchGeom (t,z) hp
    have hzFeas := depthTriangle_of_scaled ht hr hord.le hzDepth
    have hSlice := raw_slice_matches_quadratic (ε := ε) hRho hRoot ht hCap.1 hCap.2
      hxR hr hxFeasible hzFeas hxSep hzSep
    change (fun b => (z,b)) ⁻¹'
        ((branchGate t (fun b => Real.arcsin (t*b))
            (contactSamples (H t) d (H t (depths (t,x),d)+ε*t^2)) \
          branchGate t (fun b => Real.pi-Real.arcsin (t*b))
            (contactSamples (H t) d (H t (depths (t,x),d)+ε*t^2))) ∪
          (branchGate t (fun b => Real.pi-Real.arcsin (t*b))
            (contactSamples (H t) d (H t (depths (t,x),d)+ε*t^2)) \
          branchGate t (fun b => Real.arcsin (t*b))
            (contactSamples (H t) d (H t (depths (t,x),d)+ε*t^2)))) = _ at hSlice
    rw [hQ] at hSlice
    change (fun b => (z,b)) ⁻¹' event = _ at hSlice
    rw [hSlice]
    have hNormPos : 0 < normalizedReferenceExcess rho k (t,x,z) := by linarith only [hε.1, ‹ε/8 < _›]
    exact hLower t ⟨ht,htτ⟩ (by linarith only [hEnergy]) (by linarith only [hNormPos])
      hSepLow hSepHigh hMixLow hMixHigh
  have hAbove (z : ℝ × ℝ) (hz : z ∈ V) :
      ν ((fun b => (z,b)) ⁻¹' event) ≤ ENNReal.ofReal (upper*t) := by
    by_cases hzOrder : z.1 ≤ z.2
    · obtain ⟨hzR,hzDepth,hzSep⟩ := hGeomAt z hz
      have hzFeas := depthTriangle_of_scaled ht hzR hzOrder hzDepth
      obtain ⟨hSep,hMix⟩ := hCentral t (htR.trans_le hR0le)
        x (Metric.ball_subset_ball hR0le hx) z (Metric.ball_subset_ball hR0le hz)
      let diag := rotatedSeparation rho k (t,x,z)
      let mix := scaledRotatedMixed rho k (t,x,z)
      have hDiag : 0 < diag := (half_pos hG).trans hSep
      have hSlice := raw_slice_matches_quadratic (ε := ε) hRho hRoot ht hCap.1 hCap.2
        hxR hzR hxFeasible hzFeas hxSep hzSep
      dsimp only at hSlice
      have hH : contactHessian rho (t,k) (depths (t,x),
          movingJointDirection rho (capAt rho (t,k)) k (t,x)) = Q t := hQ
      rw [hH] at hSlice
      change (fun b => (z,b)) ⁻¹' event = _ at hSlice
      rw [hSlice]
      apply (reflected_quadratic_slice_bounds hDiag ht.le).1.trans
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ ht.le
      change 8*(|mix|/diag) ≤ 16/G
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hDiag hG).2
      have ha := mul_lt_mul_of_pos_right hMix (show 0 < 8*G by positivity)
      have hb := mul_lt_mul_of_pos_left hSep (show 0 < (16:ℝ) by norm_num)
      linarith only [ha,hb]
    · have hNone : (fun b : ℝ => (z,b)) ⁻¹' event = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb
        have hFeas (θ : ℝ) (h : (restoredDepth t z,θ) ∈ gate) : False := by
          have hd : restoredDepth t z ∈ depthTriangle 1 := h.1
          exact hzOrder (by simpa only [scaledDepth_of_restored ht.ne'] using
            scaledDepth_feasible ht hd)
        change ((z,b) ∈ plus ∧ (z,b) ∉ minus) ∨ ((z,b) ∈ minus ∧ (z,b) ∉ plus) at hb
        rcases hb with ⟨hYes,_⟩ | ⟨hYes,_⟩
        · exact hFeas _ hYes.2
        · exact hFeas _ hYes.2
      rw [hNone,measure_empty]
      exact zero_le
  obtain ⟨hL,hU⟩ := sliced_volume_bounds hMeasure
    Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hBelow hAbove hSupport
  refine ⟨(depths (t,x),d),⟨hxFeasible,hd⟩,hQ,?_⟩
  change ENNReal.ofReal ((lower*(μ U).toReal)*t) ≤ volume event ∧
    volume event ≤ ENNReal.ofReal ((upper*(μ V).toReal)*t)
  have hConvert (c : ℝ) (hc : 0 ≤ c) (A : Set (ℝ × ℝ)) (hAf : μ A ≠ ⊤) :
      ENNReal.ofReal ((c*(μ A).toReal)*t) = ENNReal.ofReal (c*t)*μ A := by
    rw [show c*(μ A).toReal*t = (c*t)*(μ A).toReal by ring,
      ENNReal.ofReal_mul (mul_nonneg hc ht.le),ENNReal.ofReal_toReal hAf]
  rw [hConvert lower hLowerPos.le U hUf,hConvert upper hUpperPos.le V hVf]
  exact ⟨hL,hU⟩

open MovingCapWeakGap.ContactOptimizerInvariantLaw
open private contactSamples_neg from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOptimizerInvariantLaw

theorem moving_cap_contact_branch_disagreement_volume :
    let read (input : (ℝ × ℝ) × ℝ) := angleDirection input.1 input.2
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H (t : ℝ) := contactHessian rho (t,k)
    let Q (t : ℝ) := contactInfimum rho (t,k)
    ∃ β > 0, ∀ ε ∈ Ioo 0 β, ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (∃ y ∈ cappedUnitDirections, H t y = Q t) ∧
        ∀ y ∈ cappedUnitDirections, H t y = Q t →
          let gate : Set ((ℝ × ℝ) × ℝ) :=
            {z | z.1 ∈ depthTriangle 1 ∧ H t (z.1,read (y.2,z.2)) < Q t+ε*t^2}
          let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
          let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
          let event := (plus \ minus) ∪ (minus \ plus)
          ENNReal.ofReal (C₁*t) ≤ (volume : Measure ((ℝ × ℝ) × ℝ)) event ∧
            (volume : Measure ((ℝ × ℝ) × ℝ)) event ≤ ENNReal.ofReal (C₂*t) := by
  intro read rho hRoot k H Q
  obtain ⟨β,hβ,hResult⟩ := quantitative_contact_disagreement hRoot
  refine ⟨β,hβ,?_⟩
  intro ε hε
  obtain ⟨C₁,hC₁,C₂,hC₂,hBound⟩ := hResult ε hε
  refine ⟨C₁,hC₁,C₂,hC₂,?_⟩
  let F := 𝓝[>] (0 : ℝ)
  have hPath : Tendsto (fun t : ℝ => (t,k)) F (𝓝 ((0,k) : ℝ × ℝ)) :=
    (show ContinuousAt (fun t : ℝ => (t,k)) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  filter_upwards [hPos,hBound,hPath.eventually (moving_cap_contact_observation_independent hRoot)] with
    t ht hBound hAxes
  obtain ⟨y,hy,hyQ,hBound⟩ := hBound
  refine ⟨⟨y,hy,hyQ⟩,?_⟩
  intro z hz hzQ gate plus minus event
  obtain ⟨_,hAxis,_⟩ := hAxes ht y hy hyQ z hz hzQ
  have hGateEq : gate = contactSamples (H t) y.2 (Q t+ε*t^2) := by
    change contactSamples (H t) z.2 (Q t+ε*t^2) =
      contactSamples (H t) y.2 (Q t+ε*t^2)
    rcases hAxis with h | h
    · rw [h]
    · rw [h]
      exact contactSamples_neg (normalizeCost 1 0 (t^5) (capAt rho (t,k))) y.2 (Q t+ε*t^2)
  dsimp only [event,plus,minus]
  rw [hGateEq]
  exact hBound

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementVolume
