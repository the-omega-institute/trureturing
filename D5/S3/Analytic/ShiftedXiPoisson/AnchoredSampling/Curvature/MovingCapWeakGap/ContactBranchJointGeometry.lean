/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchJointGeometry
   generality: I
   mirror-B: none(waiver:shared-proof-helper-documented-by-its-consumers)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Centered mixed and even excess estimates and support for the joint disagreement limit. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.ProfileRegularity
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchSmallExcess
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementCoefficient
import Mathlib.Analysis.Calculus.ContDiff.RCLike

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory Topology
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction WeightedCappedLimit QuarticDepthInfima
open MovingCapWeakGap ContactProfile ContactCurve ContactJointDirection ContactRegularity
open ContactSublevelVolume ContactOptimizerInvariantLaw ContactBranchDisagreementVolume
open ContactSignedDensity ContactDeficit ContactSlope
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice
open ContactBranchDisagreementCoefficient ContactBranchSmallExcess

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.ProfileRegularity


noncomputable section

private theorem two_point_error_of_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ : E} (hf : ContDiffAt ℝ 1 f x₀) :
    ∀ η > 0, ∃ R > 0, ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R,
      ‖f y - f x - fderiv ℝ f x₀ (y - x)‖ ≤ η * ‖y - x‖ := by
  intro η hη
  have h := (hf.hasStrictFDerivAt one_ne_zero).isLittleO.def hη
  obtain ⟨R,hR,hBall⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨R,hR,?_⟩
  intro x hx y hy
  have hMem : (y,x) ∈ Metric.ball (x₀,x₀) R := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hy,Metric.mem_ball.mp hx⟩
  exact hBall _ hMem

theorem two_point_error_scaled
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ : E} (hf : ContDiffAt ℝ 1 f x₀) :
    ∀ η > 0, ∃ R > 0, ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R,
      ∀ {s : ℝ}, 0 < s → ∀ u : E, y-x = s • u →
        |(f y - f x)/s - fderiv ℝ f x₀ u| ≤ η * ‖u‖ := by
  intro η hη
  obtain ⟨R,hR,hB⟩ := two_point_error_of_contDiffAt hf η hη
  refine ⟨R,hR,?_⟩
  intro x hx y hy s hs u he
  have h := hB x hx y hy
  simp only [he,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos hs] at h
  have hEq : (f y - f x)/s - fderiv ℝ f x₀ u =
      (f y - f x - s * fderiv ℝ f x₀ u)/s := by
    field_simp [hs.ne']
  rw [hEq, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  simpa only [mul_assoc, mul_comm ‖u‖ s] using h

def capRotationMixed (rho : ℝ) (p : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  scaledRotatedMixed rho p.2.1 (p.1,p.2.2)

/-- The spanning axis coordinates are smooth near the contact configuration. -/
theorem axis_coordinates_smooth_four {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    let p₀ : Param := (0,k,k,k)
    ContDiffAt ℝ 4 (capSep rho) p₀ ∧ ContDiffAt ℝ 4 (capMix rho) p₀ ∧
      ContDiffAt ℝ 4 (axisScaledMean rho) p₀ ∧ ContDiffAt ℝ 4 (axisGapCoord rho) p₀ := by
  intro p₀
  obtain ⟨_,hS,hSpos,hE⟩ := moving_joint_profile_smooth_four (w := k) (q := k) hRho hk
  have hM : ContDiffAt ℝ 4 (capMix rho) p₀ := moving_joint_mixed_smooth_four hRho hk
  have hSep : ContDiffAt ℝ 4 (capSep rho) p₀ := hS
  have hGain : ContDiffAt ℝ 4 (capGain rho) p₀ := hE
  have hScale : ContDiffAt ℝ 4 (fun p : Param => p.1) p₀ := by fun_prop
  have hGap : ContDiffAt ℝ 4 (axisGap rho) p₀ := by
    unfold axisGap
    exact hSep.add ((hScale.pow 4).mul hGain)
  have hGapPos : 0 < axisGap rho p₀ := by simpa [axisGap,capSep,p₀] using hSpos
  have hLenArg : 0 < (p₀.1^2*capMix rho p₀)^2+(axisGap rho p₀)^2 := by
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hGapPos)
  have hLen : ContDiffAt ℝ 4 (axisLength rho) p₀ := by
    unfold axisLength
    exact ((((hScale.pow 2).mul hM).pow 2).add (hGap.pow 2)).sqrt hLenArg.ne'
  have hLenPos : 0 < axisLength rho p₀ := Real.sqrt_pos.2 hLenArg
  have hU : ContDiffAt ℝ 4 (axisScaledMean rho) p₀ := by
    unfold axisScaledMean
    exact hM.neg.div hLen hLenPos.ne'
  have hV : ContDiffAt ℝ 4 (axisGapCoord rho) p₀ := hGap.div hLen hLenPos.ne'
  exact ⟨hSep,hM,hU,hV⟩

theorem axis_coordinates_smooth {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    let p₀ : Param := (0,k,k,k)
    ContDiffAt ℝ 3 (capSep rho) p₀ ∧ ContDiffAt ℝ 3 (capMix rho) p₀ ∧
      ContDiffAt ℝ 3 (axisScaledMean rho) p₀ ∧ ContDiffAt ℝ 3 (axisGapCoord rho) p₀ := by
  obtain ⟨hSep, hMixed, hMean, hGap⟩ := axis_coordinates_smooth_four hRho hk
  exact ⟨hSep.of_le (by norm_num), hMixed.of_le (by norm_num),
    hMean.of_le (by norm_num), hGap.of_le (by norm_num)⟩

/-- The scaled mixed entry is smooth jointly in the cap offset and both depth pairs. -/
theorem cap_rotation_smooth_four {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    ContDiffAt ℝ 4 (capRotationMixed rho) (0,k,(k,k),(k,k)) := by
  let o : (ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) := (0,k,(k,k),(k,k))
  obtain ⟨hSep,hM,hU,hV⟩ := axis_coordinates_smooth_four hRho hk
  let ref (p : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) : Param := (p.1,p.2.1,p.2.2.1)
  let sample (p : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) : Param := (p.1,p.2.1,p.2.2.2)
  have hRef : ContDiffAt ℝ 4 ref o := by unfold ref; fun_prop
  have hSample : ContDiffAt ℝ 4 sample o := by unfold sample; fun_prop
  have hRefU := hU.comp o hRef
  have hRefV := hV.comp o hRef
  have hSampleSep := hSep.comp o hSample
  have hSampleM := hM.comp o hSample
  have ht : ContDiffAt ℝ 4 (fun p : (ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) => p.1) o := by fun_prop
  exact ((hSampleSep.neg.mul hRefU).mul hRefV).add
    (hSampleM.mul ((((ht.pow 2).mul hRefU).pow 2).sub (hRefV.pow 2)))

theorem cap_rotation_smooth {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    ContDiffAt ℝ 3 (capRotationMixed rho) (0,k,(k,k),(k,k)) := by
  exact (cap_rotation_smooth_four hRho hk).of_le (by norm_num)

private theorem scaled_rotation_smooth_at_contact {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    ContDiffAt ℝ 1 (scaledRotatedMixed rho k) (0,(k,k),(k,k)) := by
  let lift (p : MixedParam) : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) := (p.1,k,p.2.1,p.2.2)
  let o : MixedParam := (0,(k,k),(k,k))
  have hLift : ContDiffAt ℝ 1 lift o := by unfold lift; fun_prop
  have hSmooth : ContDiffAt ℝ 1 (capRotationMixed rho) (lift o) :=
    (cap_rotation_smooth hRho hk).of_le (by norm_num)
  exact hSmooth.comp o hLift

theorem scaled_rotation_sample_derivative {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    let c := -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2))
    HasFDerivAt (fun z : ℝ × ℝ => scaledRotatedMixed rho k (0,(k,k),z))
      ((k*c) • ContinuousLinearMap.snd ℝ ℝ ℝ) (k,k) := by
  intro c
  have hF : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (k,k) :=
    hasFDerivAt_fst
  have hS : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (k,k) :=
    hasFDerivAt_snd
  have hP := (hF.mul (hS.sub_const k)).mul_const c
  have hP' : HasFDerivAt (fun z : ℝ × ℝ => z.1*(z.2-k)*c)
      ((k*c) • ContinuousLinearMap.snd ℝ ℝ ℝ) (k,k) := by
    simpa only [Pi.mul_apply, Prod.fst, Prod.snd, sub_self, zero_smul, add_zero,
      smul_smul, mul_comm c k] using hP
  apply hP'.congr_of_eventuallyEq
  have hLocal : ∀ᶠ z : ℝ × ℝ in 𝓝 (k,k), 0 < z.1 :=
    continuous_fst.continuousAt.eventually (Ioi_mem_nhds hk)
  filter_upwards [hLocal] with z hz
  rw [(scaled_rotation_extension (q := z.2) hRho hk.ne' hz.ne').2]
  dsimp [c]
  ring

private theorem scaled_rotation_derivative_on_sample {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) (u : ℝ × ℝ) :
    let c := -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2))
    fderiv ℝ (scaledRotatedMixed rho k) (0,(k,k),(k,k)) (0,(0,0),u) = k*c*u.2 := by
  intro c
  let lift (z : ℝ × ℝ) : MixedParam := (0,(k,k),z)
  let inject : (ℝ × ℝ) →L[ℝ] MixedParam :=
    (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ))
  have hLift : HasFDerivAt lift inject (k,k) := by
    have h := (inject.hasFDerivAt (x := (k,k))).const_add (0,(k,k),(0,0))
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall (fun z => by simp [lift,inject])
  have hSmooth := scaled_rotation_smooth_at_contact hRho hk.ne'
  have hDeriv := (hSmooth.differentiableAt one_ne_zero).hasFDerivAt.comp (k,k) hLift
  have hExact := scaled_rotation_sample_derivative hRho hk
  change HasFDerivAt (scaledRotatedMixed rho k ∘ lift)
    ((k*c) • ContinuousLinearMap.snd ℝ ℝ ℝ) (k,k) at hExact
  have hEq := congrArg (fun P : (ℝ × ℝ) →L[ℝ] ℝ => P u) (hDeriv.unique hExact)
  have hInject : inject u = (0,(0,0),u) := rfl
  change fderiv ℝ (scaledRotatedMixed rho k) (lift (k,k)) (inject u) =
    ((k*c) • ContinuousLinearMap.snd ℝ ℝ ℝ) u at hEq
  rw [hInject] at hEq
  change fderiv ℝ (scaledRotatedMixed rho k) (lift (k,k)) (0,(0,0),u) = k*c*u.2 at hEq
  exact hEq

private theorem scaled_rotation_sample_difference {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    let c := -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2))
    ∀ η > 0, ∃ R > 0, ∀ (t : ℝ) (ref z : ℝ × ℝ),
      (t,ref,ref) ∈ Metric.ball ((0,(k,k),(k,k)) : MixedParam) R →
      (t,ref,z) ∈ Metric.ball ((0,(k,k),(k,k)) : MixedParam) R →
      ∀ {s : ℝ}, 0 < s → ∀ u : ℝ × ℝ, z-ref = s • u →
        |(scaledRotatedMixed rho k (t,ref,z) - scaledRotatedMixed rho k (t,ref,ref))/s
            - k*c*u.2| ≤ η*‖u‖ := by
  intro c η hη
  obtain ⟨R,hR,hBall⟩ := two_point_error_scaled (scaled_rotation_smooth_at_contact hRho hk.ne') η hη
  refine ⟨R,hR,?_⟩
  intro t ref z hRef hZ s hs u hu
  let w : MixedParam := (0,(0,0),u)
  have hDiff : ((t,ref,z) : MixedParam) - (t,ref,ref) = s • w := by
    change (t-t,ref-ref,z-ref) = _
    rw [sub_self,sub_self,hu]
    simp [w]
    rfl
  have h := hBall (t,ref,ref) hRef (t,ref,z) hZ hs w hDiff
  have hw : ‖w‖ = ‖u‖ := by
    have hZero : ((0,0) : ℝ × ℝ) = 0 := rfl
    simp [w,hZero,Prod.norm_def]
  rw [hw] at h
  change |(scaledRotatedMixed rho k (t,ref,z) - scaledRotatedMixed rho k (t,ref,ref))/s -
    fderiv ℝ (scaledRotatedMixed rho k) (0,(k,k),(k,k)) (0,(0,0),u)| ≤ _ at h
  have hDeriv := scaled_rotation_derivative_on_sample hRho hk u
  rw [hDeriv] at h
  exact h

theorem scaled_rotated_mixed_at_ref {rho k t : ℝ} {x : ℝ × ℝ}
    (hSep : 0 < capSep rho (t,k,x)) :
    scaledRotatedMixed rho k (t,x,x) = 0 := by
  let G := capSep rho (t,k,x)
  let b := capMix rho (t,k,x)
  let s := Real.sqrt (G^2+4*(t^2*b)^2)
  let T := axisGap rho (t,k,x)
  let N := axisLength rho (t,k,x)
  have hG : 0 < G := hSep
  have hS : 0 ≤ s := Real.sqrt_nonneg _
  have hDen : s+G ≠ 0 := (add_pos_of_nonneg_of_pos hS hG).ne'
  have hSq : s^2 = G^2+4*(t^2*b)^2 := Real.sq_sqrt (by positivity)
  have hT : T = (s+G)/2 := by
    change G+t^4*(2*b^2/(s+G)) = (s+G)/2
    field_simp [hDen]
    linear_combination -hSq
  have hTpos : 0 < T := by rw [hT]; positivity
  have hN : N ≠ 0 := (Real.sqrt_pos.2
    (add_pos_of_nonneg_of_pos (sq_nonneg (t^2*b)) (sq_pos_of_pos hTpos))).ne'
  have hEq : G*T+(t^2*b)^2-T^2 = 0 := by
    rw [hT]
    linear_combination -hSq/4
  change (-G)*(-b/N)*(T/N)+b*((t^2*(-b/N))^2-(T/N)^2) = 0
  calc
    _ = b*(G*T+(t^2*b)^2-T^2)/N^2 := by field_simp [hN]; ring
    _ = 0 := by rw [hEq]; simp

/-- Both the reference and shifted sample lie in one fixed neighborhood uniformly on bounded rescaled depths. -/
theorem uniform_centered_depth_neighborhood {x : ℝ → ℝ × ℝ} {s : ℝ → ℝ} {k R δ : ℝ}
    (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (_hR : 0 ≤ R) (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ w : ℝ × ℝ, ‖w‖ ≤ R →
      (t,x t,x t) ∈ Metric.ball ((0,(k,k),(k,k)) : MixedParam) δ ∧
      (t,x t,s t • w+x t) ∈ Metric.ball ((0,(k,k),(k,k)) : MixedParam) δ := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hsR : Tendsto (fun t => ‖s t‖*R) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using hs.norm.mul_const R
  filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hδ),
    hx.eventually (Metric.ball_mem_nhds (k,k) (half_pos hδ)),
    hsR.eventually (Iio_mem_nhds (half_pos hδ))] with t ht hx hsR
  intro w hw
  have hSample : dist (s t • w+x t) (k,k) < δ := by
    have hShift : ‖s t • w‖ < δ/2 := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_lt hsR
    rw [dist_eq_norm,add_sub_assoc]
    have hNorm := Metric.mem_ball.mp hx
    rw [dist_eq_norm] at hNorm
    exact (norm_add_le _ _).trans_lt (by linarith only [hShift,hNorm])
  have hxδ := (Metric.mem_ball.mp hx).trans (half_lt_self hδ)
  constructor
  · rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp ht) (max_lt hxδ hxδ)
  · rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp ht) (max_lt hxδ hSample)

/-- The mixed entry has a uniform first-order difference estimate about the moving reference. -/
theorem centered_mix_error {rho k R : ℝ}
    (hRoot : anchorRadialNumerator rho = 0) (hRho : rho ∈ Ioo 0 1)
    (hk : 0 < k) (hR : 0 ≤ R)
    {x : ℝ → ℝ × ℝ} (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    {s : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ w : ℝ × ℝ, ‖w‖ ≤ R →
      |scaledRotatedMixed rho k (t,x t,s t • w+x t)/s t -
        2*radialCoefficient rho rho 1*k*w.2| ≤ η*‖w‖ := by
  let c := -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2))
  obtain ⟨δ,hδ,hDiff⟩ := scaled_rotation_sample_difference hRho hk η hη
  have hC : c = 2*radialCoefficient rho rho 1 := by
    have h := radial_mixed_identity hRoot hRho
    dsimp only [c]
    rw [← neg_div]
    convert h using 1
    ring
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hGeo := (ht.prodMk_nhds hx).eventually
    (nearby_scaled_depth_geometry (k := k) (q := k) hRho hk)
  filter_upwards [hGeo,hS,uniform_centered_depth_neighborhood hx hs hR hδ]
    with t hGeo hSt hBall
  intro w hw
  have hZero := scaled_rotated_mixed_at_ref hGeo.2.2
  have hShift : (s t • w+x t)-x t = s t • w := add_sub_cancel_right _ _
  obtain ⟨hRef,hZ⟩ := hBall w hw
  have h := hDiff t (x t) (s t • w+x t) hRef hZ hSt w hShift
  change |(scaledRotatedMixed rho k (t,x t,s t • w+x t) -
    scaledRotatedMixed rho k (t,x t,x t))/s t - k*c*w.2| ≤ η*‖w‖ at h
  rw [hZero,sub_zero,hC,mul_comm k] at h
  exact h

theorem scaled_depth_of_depths {t : ℝ} (ht : t ≠ 0) (x : ℝ × ℝ) :
    scaledDepth t (depths (t,x)) = x := by
  apply Prod.ext <;> dsimp [depths,scaledDepth] <;> field_simp [ht] <;> ring

/-- The even excess about an interior attainer has the rescaled quadratic limit. -/
theorem normalized_even_excess_at_attainer
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {x : ℝ → ℝ × ℝ} (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    (hX : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let d := movingJointDirection rho (capAt rho (t,k)) k (t,x t)
      (depths (t,x t),d) ∈ cappedUnitDirections ∧
        contactHessian rho (t,k) (depths (t,x t),d) = contactInfimum rho (t,k))
    (hInside : ∀ᶠ t in 𝓝[>] (0:ℝ), (x t).1 < (x t).2)
    {s : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t)
    {z : ℝ × ℝ}
    (hOrd : ∀ᶠ t in 𝓝[>] (0:ℝ), (s t • z+x t).1 ≤ (s t • z+x t).2) :
    Tendsto (fun t => normalizedReferenceExcess rho k (t,x t,s t • z+x t)/(s t)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (5*anchorScaleCoefficient rho 1*z.1^2+
        radialCoefficient rho rho 1*z.2^2)) := by
  subst k
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  let F := 𝓝[>] (0:ℝ)
  let A := anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let G := jointSeparation rho (0,k,k)
  let d (t : ℝ) := movingJointDirection rho (capAt rho (t,k)) k (t,x t)
  let zt (t : ℝ) := s t • z+x t
  let H (t : ℝ) := contactHessian rho (t,k)
  let Q (t : ℝ) := contactInfimum rho (t,k)
  change Tendsto (fun t => normalizedReferenceExcess rho k (t,x t,zt t)/(s t)^2)
    F (𝓝 (5*A*z.1^2+D*z.2^2))
  obtain ⟨hRho,_,_,_,hk,_,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hPath := ht.prodMk_nhds (tendsto_const_nhds (x := k))
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hz : Tendsto zt F (𝓝 (k,k)) := by
    simpa [zt] using (hs.smul (tendsto_const_nhds (x := z))).add hx
  have hxGeo := (ht.prodMk_nhds hx).eventually
    (nearby_scaled_depth_geometry (k := k) (q := k) hRho hk)
  have hzGeo := (ht.prodMk_nhds hz).eventually
    (nearby_scaled_depth_geometry (k := k) (q := k) hRho hk)
  apply Metric.tendsto_nhds.2
  intro δ hδ
  let η := δ/(1+z.1^2+z.2^2)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨R,hR,_,_,hModel⟩ := moving_cap_joint_depth_direction_error hRoot η hη
  filter_upwards [hPath.eventually hModel,
    hPath.eventually (moving_cap_contact_observation_independent hRoot),
    hX,hInside,hOrd,hS,hPos,hxGeo,hzGeo,
    hPath.eventually (capAt_admissible hRho),hz.eventually (Metric.ball_mem_nhds (k,k) hR)]
    with t hModel hInv hxOpt hxInterior hzOrd hSt htt hxg hzg hCap hzBall
  change (depths (t,x t),d t) ∈ cappedUnitDirections ∧
    H t (depths (t,x t),d t) = Q t at hxOpt
  obtain ⟨y,hy,hyQ,_,hComp,hLoc,_⟩ := hModel htt
  obtain ⟨hyDepth,hyAxis,_⟩ := hInv htt (depths (t,x t),d t) hxOpt.1 hxOpt.2 y hy hyQ
  have hxEq : scaledDepth t y.1 = x t := by
    rw [show y.1 = depths (t,x t) from hyDepth,scaled_depth_of_depths htt.ne']
  have hComp' : (movingGradient rho ((t,k),x t)).2*((x t).1-(x t).2) = 0 := by
    simpa only [hxEq] using hComp
  have hMu : (movingGradient rho ((t,k),x t)).2 = 0 :=
    (mul_eq_zero.mp hComp').resolve_right (sub_ne_zero.mpr hxInterior.ne)
  obtain ⟨hzFeas,hEst⟩ := hLoc (zt t) hzBall hzOrd (d t) hxOpt.1.2
  have hDet : directionDet y.2 (d t) = 0 := by
    rcases hyAxis with hyAxis | hyAxis <;> rw [hyAxis] <;> unfold directionDet <;> simp <;> ring
  change |(H t (depths (t,zt t),d t)-Q t)/t^2 -
      ((movingGradient rho ((t,k),scaledDepth t y.1)).2*((zt t).2-(zt t).1)+
       5*A*((zt t).1-(scaledDepth t y.1).1)^2+D*((zt t).2-(scaledDepth t y.1).2)^2+
        G*(directionDet y.2 (d t)/t)^2)| ≤
      η*(((zt t).1-(scaledDepth t y.1).1)^2+((zt t).2-(scaledDepth t y.1).2)^2+
        (directionDet y.2 (d t)/t)^2) at hEst
  have hExact := exact_normalized_reference_excess hRho hRoot htt hCap.1 hCap.2
    hxg.1 hzg.1 hxOpt.1.1 hzFeas.1 hxg.2.2 hzg.2.2
  change (H t (depths (t,zt t),d t)-H t (depths (t,x t),d t))/t^2 =
    normalizedReferenceExcess rho k (t,x t,zt t) at hExact
  rw [hxOpt.2] at hExact
  have hDx : (zt t).1-(x t).1 = s t*z.1 := by change (s t*z.1+(x t).1)-(x t).1 = _; ring
  have hDy : (zt t).2-(x t).2 = s t*z.2 := by change (s t*z.2+(x t).2)-(x t).2 = _; ring
  rw [hExact,hxEq,hMu,hDet,hDx,hDy] at hEst
  simp only [zero_mul,zero_add,zero_div,zero_pow (by decide : 2 ≠ 0),add_zero] at hEst
  simp only [mul_zero,add_zero] at hEst
  have hDifference :
      normalizedReferenceExcess rho k (t,x t,zt t)/(s t)^2 - (5*A*z.1^2+D*z.2^2) =
        (normalizedReferenceExcess rho k (t,x t,zt t)-(s t)^2*(5*A*z.1^2+D*z.2^2))/(s t)^2 := by
    field_simp [hSt.ne']
  rw [Real.dist_eq,hDifference]
  rw [abs_div,abs_of_pos (sq_pos_of_pos hSt)]
  apply (div_lt_iff₀ (sq_pos_of_pos hSt)).2
  have hE : (s t)^2*(5*A*z.1^2+D*z.2^2) = 5*A*(s t*z.1)^2+D*(s t*z.2)^2 := by ring
  rw [hE]
  apply hEst.trans_lt
  have hηδ : η*(z.1^2+z.2^2) < δ := by
    have hKey : η*(1+z.1^2+z.2^2) = δ := by dsimp [η]; field_simp
    linarith only [hKey,hη]
  calc
    η*((s t*z.1)^2+(s t*z.2)^2) = η*(z.1^2+z.2^2)*(s t)^2 := by ring
    _ < δ*(s t)^2 := mul_lt_mul_of_pos_right hηδ (sq_pos_of_pos hSt)

private theorem local_depth_budget {H D G η μ a r v δ b ε : ℝ}
    (hH : 2*η ≤ H) (hD : 2*η ≤ D) (hG : η ≤ G)
    (hμ : 0 ≤ μ) (hδ : 0 ≤ δ)
    (hEst : |a-(μ*δ+H*r^2+D*v^2+G*b^2)| ≤ η*(r^2+v^2+b^2))
    (ha : a < ε) :
    η*(r^2+v^2) < ε := by
  have hLow := (abs_le.mp hEst).1
  nlinarith only [hLow,ha,mul_nonneg hμ hδ,
    mul_nonneg (sub_nonneg.mpr hH) (sq_nonneg r),
    mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg v),
    mul_nonneg (sub_nonneg.mpr hG) (sq_nonneg b)]

private theorem normalized_depth_radius {η s : ℝ} {w : ℝ × ℝ}
    (hη : 0 < η) (hs : 0 < s) (h : η*((s*w.1)^2+(s*w.2)^2) < s^2) :
    ‖w‖ < Real.sqrt (1/η) := by
  have hRsq : (Real.sqrt (1/η))^2 = 1/η :=
    Real.sq_sqrt (by positivity)
  have hFactor :
      (s^2)*(η*(w.1^2+w.2^2))=η*((s*w.1)^2+(s*w.2)^2) := by ring
  rw [← hFactor] at h
  have hScaled : η*(w.1^2+w.2^2)<1 := by
    have h' : s^2*(η*(w.1^2+w.2^2)) < s^2*1 := by simpa only [mul_one] using h
    exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos hs)).1 h'
  have hSq : w.1^2+w.2^2 < 1/η := (lt_div_iff₀ hη).2 (by linarith only [hScaled])
  rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨(Real.lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; nlinarith only [hSq,sq_nonneg w.2]),
    (Real.lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; nlinarith only [hSq,sq_nonneg w.1])⟩

/-- The rescaled depth projection of the branch disagreement stays in a fixed ball. -/
theorem uniform_variable_scaled_depth_support {ι : Type*} {F : Filter ι}
    {time : ι → ℝ} (ht : Tendsto time F (𝓝 0)) (hPos : ∀ᶠ i in F, 0 < time i)
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {w : ι → ℝ} (hw : Tendsto w F (𝓝 k))
    {x : ι → ℝ × ℝ}
    (hX : ∀ᶠ i in F,
      let d := movingJointDirection rho (capAt rho (time i,w i)) (w i) (time i,x i)
      (depths (time i,x i),d) ∈ cappedUnitDirections ∧
        contactHessian rho (time i,w i) (depths (time i,x i),d) = contactInfimum rho (time i,w i))
    {s : ι → ℝ} (hs : Tendsto s F (𝓝 0))
    (hS : ∀ᶠ i in F, 0 < s i) :
    ∃ R > 0, ∀ᶠ i in F,
      let d := movingJointDirection rho (capAt rho (time i,w i)) (w i) (time i,x i)
      ∀ (v : ℝ × ℝ) (b : ℝ),
        (s i • v+x i,b) ∈ branchDisagreementEvent rho (w i) ((s i)^2) d (time i) → ‖v‖ < R := by
  subst k
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  let H (i : ι) := contactHessian rho (time i,w i)
  let Q (i : ι) := contactInfimum rho (time i,w i)
  let A := anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let G := jointSeparation rho (0,k,k)
  let η := min (5*A) (min D G)/2
  obtain ⟨hRho,hA,_,hD,hk,_,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hG : 0 < G := by
    obtain ⟨_,_,hpos,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hpos
  change 0 < A at hA
  change 0 < D at hD
  have hη : 0 < η := half_pos (lt_min (by positivity) (lt_min hD hG))
  have hη₁ : 2*η ≤ 5*A := by dsimp [η]; linarith only [min_le_left (5*A) (min D G)]
  have hη₂ : 2*η ≤ D := by
    dsimp [η]
    linarith only [(min_le_right (5*A) (min D G)).trans (min_le_left D G)]
  have hη₃ : η ≤ G := by
    dsimp [η]
    linarith only [(min_le_right (5*A) (min D G)).trans (min_le_right D G),hG]
  obtain ⟨_,_,α,hα,hModel⟩ := moving_cap_joint_depth_direction_error hRoot η hη
  refine ⟨Real.sqrt (1/η),by positivity,?_⟩
  have hPath := ht.prodMk_nhds hw
  have hSmall : ∀ᶠ i in F, (s i)^2 < α := by
    have h := (hs.pow 2).eventually (Iio_mem_nhds (show (0:ℝ)^2<α by simpa using hα))
    exact h
  filter_upwards [hX,hS,hPos,hSmall,hPath.eventually hModel,
    hPath.eventually (moving_cap_contact_observation_independent hRoot)]
    with i hXt hSt htt hSmall hModel hInv
  let t := time i
  intro d v b hb
  let z := s i • v+x i
  change (depths (t,x i),d) ∈ cappedUnitDirections ∧
    H i (depths (t,x i),d) = Q i at hXt
  obtain ⟨y,hy,hyQ,hμ,_,_,hNear⟩ := hModel htt
  obtain ⟨hyDepth,_,_⟩ := hInv htt (depths (t,x i),d) hXt.1 hXt.2 y hy hyQ
  have hxEq : scaledDepth t y.1 = x i := by
    rw [show y.1 = depths (t,x i) from hyDepth]
    exact scaled_depth_of_depths htt.ne' (x i)
  have hClose (θ : ℝ) (hGate : (restoredDepth t z,θ) ∈
      contactSamples (H i) d (Q i+(s i)^2*t^2)) : ‖v‖ < Real.sqrt (1/η) := by
    let dir := angleDirection d θ
    let y' := (restoredDepth t z,dir)
    have hy' : y' ∈ cappedUnitDirections := ⟨hGate.1,angleDirection_unit hXt.1.2 θ⟩
    have hPass : H i y' < Q i+(s i)^2*t^2 := hGate.2
    have hThreshold : Q i+(s i)^2*t^2 < Q i+α*t^2 := by
      have h := mul_lt_mul_of_pos_right hSmall (sq_pos_of_pos htt)
      linarith only [h]
    have hClose := hNear y' hy' (hPass.trans hThreshold)
    have hz' : scaledDepth t y'.1 = z := scaledDepth_of_restored htt.ne' z
    have hzOrd : z.1 ≤ z.2 := by rw [← hz']; exact scaledDepth_feasible htt hy'.1
    have ha : (H i y'-Q i)/t^2 < (s i)^2 := (div_lt_iff₀ (sq_pos_of_pos htt)).2 (by linarith only [hPass])
    have hμ' : 0 ≤ (movingGradient rho ((t,w i),x i)).2 := by
      change 0 ≤ (movingGradient rho ((t,w i),scaledDepth t y.1)).2 at hμ
      simpa only [hxEq] using hμ
    have hEst := hClose.2
    change |(H i y'-Q i)/t^2 -
        ((movingGradient rho ((t,w i),scaledDepth t y.1)).2*((scaledDepth t y'.1).2-(scaledDepth t y'.1).1)+
          5*A*((scaledDepth t y'.1).1-(scaledDepth t y.1).1)^2+
          D*((scaledDepth t y'.1).2-(scaledDepth t y.1).2)^2+G*(directionDet y.2 y'.2/t)^2)| ≤
      η*(((scaledDepth t y'.1).1-(scaledDepth t y.1).1)^2+
         ((scaledDepth t y'.1).2-(scaledDepth t y.1).2)^2+(directionDet y.2 y'.2/t)^2) at hEst
    have hX : z.1-(x i).1 = s i*v.1 := by change s i*v.1+(x i).1-(x i).1 = _; ring
    have hY : z.2-(x i).2 = s i*v.2 := by change s i*v.2+(x i).2-(x i).2 = _; ring
    rw [hz',hxEq,hX,hY] at hEst
    exact normalized_depth_radius hη hSt
      (local_depth_budget hη₁ hη₂ hη₃ hμ' (sub_nonneg.mpr hzOrd) hEst ha)
  rcases hb with ⟨h,_⟩ | ⟨h,_⟩
  · exact hClose _ h.2
  · exact hClose _ h.2

theorem variable_scaled_depth_support
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {w : ℝ → ℝ} (hw : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 k))
    {x : ℝ → ℝ × ℝ}
    (hX : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let d := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
      (depths (t,x t),d) ∈ cappedUnitDirections ∧
        contactHessian rho (t,w t) (depths (t,x t),d) = contactInfimum rho (t,w t))
    {s : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t) :
    ∃ R > 0, ∀ᶠ t in 𝓝[>] (0:ℝ),
      let d := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
      ∀ (v : ℝ × ℝ) (b : ℝ),
        (s t • v+x t,b) ∈ branchDisagreementEvent rho (w t) ((s t)^2) d t → ‖v‖ < R := by
  exact uniform_variable_scaled_depth_support
    (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    self_mem_nhdsWithin hRoot hk hw hX hs hS

/-- The nominal cap has the same rescaled depth support bound. -/
theorem nominal_scaled_depth_support
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {x : ℝ → ℝ × ℝ}
    (hX : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let d := movingJointDirection rho (capAt rho (t,k)) k (t,x t)
      (depths (t,x t),d) ∈ cappedUnitDirections ∧
        contactHessian rho (t,k) (depths (t,x t),d) = contactInfimum rho (t,k))
    {s : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t) :
    ∃ R > 0, ∀ᶠ t in 𝓝[>] (0:ℝ),
      let d := movingJointDirection rho (capAt rho (t,k)) k (t,x t)
      ∀ (w : ℝ × ℝ) (b : ℝ),
        (s t • w+x t,b) ∈ branchDisagreementEvent rho k ((s t)^2) d t → ‖w‖ < R :=
  variable_scaled_depth_support hRoot hk tendsto_const_nhds hX hs hS

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
