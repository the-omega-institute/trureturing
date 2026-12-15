/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchVariableGeometry
   generality: I
   mirror-B: none(waiver:shared-proof-helper-documented-by-its-consumers)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform centered estimates and attaining directions for a varying contact cap. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry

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
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry

open MovingCapWeakGap.ContactMultiplier

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry

noncomputable section

abbrev CapRotation := ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)

private def capRotationMixed (rho : ℝ) (p : CapRotation) : ℝ :=
  scaledRotatedMixed rho p.2.1 (p.1,p.2.2)

def capRotationSeparation (rho : ℝ) (p : CapRotation) : ℝ :=
  rotatedSeparation rho p.2.1 (p.1,p.2.2)
private theorem cap_rotation_smooth {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    ContDiffAt ℝ 1 (capRotationMixed rho) (0,k,(k,k),(k,k)) := by
  let p₀ : Param := (0,k,k,k)
  let o : CapRotation := (0,k,(k,k),(k,k))
  obtain ⟨_,hS,hSpos,hE⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk
  have hM : ContDiffAt ℝ 3 (capMix rho) p₀ := moving_joint_mixed_smooth hRho hk
  have hSep : ContDiffAt ℝ 3 (capSep rho) p₀ := hS
  have hGain : ContDiffAt ℝ 3 (capGain rho) p₀ := hE
  have hScale : ContDiffAt ℝ 3 (fun p : Param => p.1) p₀ := by fun_prop
  have hGap : ContDiffAt ℝ 3 (axisGap rho) p₀ := by
    unfold axisGap
    exact hSep.add ((hScale.pow 4).mul hGain)
  have hGapPos : 0 < axisGap rho p₀ := by simpa [axisGap,capSep,p₀] using hSpos
  have hLenArg : 0 < (p₀.1^2*capMix rho p₀)^2+(axisGap rho p₀)^2 := by
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hGapPos)
  have hLen : ContDiffAt ℝ 3 (axisLength rho) p₀ := by
    unfold axisLength
    exact ((((hScale.pow 2).mul hM).pow 2).add (hGap.pow 2)).sqrt hLenArg.ne'
  have hLenPos : 0 < axisLength rho p₀ := Real.sqrt_pos.2 hLenArg
  have hU : ContDiffAt ℝ 3 (axisScaledMean rho) p₀ := by
    unfold axisScaledMean
    exact hM.neg.div hLen hLenPos.ne'
  have hV : ContDiffAt ℝ 3 (axisGapCoord rho) p₀ := hGap.div hLen hLenPos.ne'
  let ref (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.1)
  let sample (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.2)
  have hRef : ContDiffAt ℝ 3 ref o := by unfold ref; fun_prop
  have hSample : ContDiffAt ℝ 3 sample o := by unfold sample; fun_prop
  have hRefU := hU.comp o hRef
  have hRefV := hV.comp o hRef
  have hSampleSep := hSep.comp o hSample
  have hSampleM := hM.comp o hSample
  have ht : ContDiffAt ℝ 3 (fun p : CapRotation => p.1) o := by fun_prop
  have hRot : ContDiffAt ℝ 3 (capRotationMixed rho) o :=
    ((hSampleSep.neg.mul hRefU).mul hRefV).add
      (hSampleM.mul ((((ht.pow 2).mul hRefU).pow 2).sub (hRefV.pow 2)))
  exact hRot.of_le (by norm_num)

private theorem cap_rotation_derivative_on_sample {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) (u : ℝ × ℝ) :
    let c := -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2))
    fderiv ℝ (capRotationMixed rho) (0,k,(k,k),(k,k)) (0,0,(0,0),u) = k*c*u.2 := by
  intro c
  let lift (z : ℝ × ℝ) : CapRotation := (0,k,(k,k),z)
  let inject : (ℝ × ℝ) →L[ℝ] CapRotation :=
    (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)))
  have hLift : HasFDerivAt lift inject (k,k) := by
    have h := (inject.hasFDerivAt (x := (k,k))).const_add (0,k,(k,k),(0,0))
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall (fun z => by simp [lift,inject])
  have hSmooth := cap_rotation_smooth hRho hk.ne'
  have hDeriv := (hSmooth.differentiableAt one_ne_zero).hasFDerivAt.comp (k,k) hLift
  have hExact := scaled_rotation_sample_derivative hRho hk
  change HasFDerivAt (capRotationMixed rho ∘ lift)
    ((k*c) • ContinuousLinearMap.snd ℝ ℝ ℝ) (k,k) at hExact
  have hEq := congrArg (fun P : (ℝ × ℝ) →L[ℝ] ℝ => P u) (hDeriv.unique hExact)
  have hInject : inject u = (0,0,(0,0),u) := rfl
  change fderiv ℝ (capRotationMixed rho) (lift (k,k)) (inject u) =
    ((k*c) • ContinuousLinearMap.snd ℝ ℝ ℝ) u at hEq
  rw [hInject] at hEq
  change fderiv ℝ (capRotationMixed rho) (lift (k,k)) (0,0,(0,0),u) = k*c*u.2 at hEq
  exact hEq

private theorem cap_rotation_sample_difference {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    let c := -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2))
    ∀ η > 0, ∃ R > 0, ∀ (t w : ℝ) (ref z : ℝ × ℝ),
      (t,w,ref,ref) ∈ Metric.ball ((0,k,(k,k),(k,k)) : CapRotation) R →
      (t,w,ref,z) ∈ Metric.ball ((0,k,(k,k),(k,k)) : CapRotation) R →
      ∀ {s : ℝ}, 0 < s → ∀ u : ℝ × ℝ, z-ref = s • u →
        |(capRotationMixed rho (t,w,ref,z) - capRotationMixed rho (t,w,ref,ref))/s
            - k*c*u.2| ≤ η*‖u‖ := by
  intro c η hη
  obtain ⟨R,hR,hBall⟩ := two_point_error_scaled (cap_rotation_smooth hRho hk.ne') η hη
  refine ⟨R,hR,?_⟩
  intro t w ref z hRef hZ s hs u hu
  let delta : CapRotation := (0,0,(0,0),u)
  have hDiff : ((t,w,ref,z) : CapRotation) - (t,w,ref,ref) = s • delta := by
    change (t-t,w-w,ref-ref,z-ref) = _
    rw [sub_self,sub_self,hu]
    simp [delta]
    rfl
  have h := hBall (t,w,ref,ref) hRef (t,w,ref,z) hZ hs delta hDiff
  have hw : ‖delta‖ = ‖u‖ := by
    have hZero : ((0,0) : ℝ × ℝ) = 0 := rfl
    simp [delta,hZero,Prod.norm_def]
  rw [hw] at h
  change |(capRotationMixed rho (t,w,ref,z) - capRotationMixed rho (t,w,ref,ref))/s -
    fderiv ℝ (capRotationMixed rho) (0,k,(k,k),(k,k)) (0,0,(0,0),u)| ≤ _ at h
  have hDeriv := cap_rotation_derivative_on_sample hRho hk u
  rw [hDeriv] at h
  exact h

theorem variable_depth_geometry {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    ∀ᶠ p : Param in 𝓝 (0,k,k,k),
      0 < p.2.2.1 ∧ p.1*(p.2.2.1+p.2.2.2) < 1 ∧ 0 < capSep rho p := by
  obtain ⟨_,hSep,hSepPos,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk.ne'
  have hDepth : ContinuousAt (fun p : Param => p.2.2.1) (0,k,k,k) := by fun_prop
  have hSum : ContinuousAt (fun p : Param => p.1*(p.2.2.1+p.2.2.2)) (0,k,k,k) := by fun_prop
  exact (hDepth.eventually (Ioi_mem_nhds hk)).and
    ((hSum.eventually (Iio_mem_nhds (by simp : (0:ℝ)*(k+k) < 1))).and
      (hSep.continuousAt.eventually (Ioi_mem_nhds hSepPos)))

theorem variable_even_excess_estimate
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {x : ℝ → ℝ × ℝ} (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    {w : ℝ → ℝ} (hw : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 k))
    (hX : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let dir := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
      (depths (t,x t),dir) ∈ cappedUnitDirections ∧
        contactHessian rho (t,w t) (depths (t,x t),dir) = contactInfimum rho (t,w t)) :
    ∀ η > 0, ∃ R > 0, ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ z ∈ Metric.ball (k,k) R, z.1 ≤ z.2 →
        let μ := (movingGradient rho ((t,w t),x t)).2
        let H := 5*anchorScaleCoefficient rho 1
        let D := radialCoefficient rho rho 1
        |normalizedReferenceExcess rho (w t) (t,x t,z) -
          (μ*(z.2-z.1)+H*(z.1-(x t).1)^2+D*(z.2-(x t).2)^2)| ≤
            η*((z.1-(x t).1)^2+(z.2-(x t).2)^2) := by
  subst k
  intro η hη
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  let F := 𝓝[>] (0:ℝ)
  let H (t : ℝ) := contactHessian rho (t,w t)
  let Q (t : ℝ) := contactInfimum rho (t,w t)
  let dir (t : ℝ) := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
  let G := jointSeparation rho (0,k,k)
  obtain ⟨hRho,_,_,_,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hPath := ht.prodMk_nhds hw
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hxGeo := (ht.prodMk_nhds (hw.prodMk_nhds hx)).eventually (variable_depth_geometry hRho hk)
  obtain ⟨R,hR,_,_,hModel⟩ := moving_cap_joint_depth_direction_error hRoot η hη
  obtain ⟨S,hS,hBox⟩ := Metric.eventually_nhds_iff_ball.mp (variable_depth_geometry hRho hk)
  refine ⟨min R S,lt_min hR hS,?_⟩
  filter_upwards [hPath.eventually hModel,
    hPath.eventually (moving_cap_contact_observation_independent hRoot),
    hX,hPos,hxGeo,hPath.eventually (capAt_admissible hRho),
    ht.eventually (Metric.ball_mem_nhds (0:ℝ) hS),
    hw.eventually (Metric.ball_mem_nhds k hS)]
      with t hModel hInv hxOpt htt hxg hCap hT hW
  intro z hz hOrd
  have hzR := Metric.ball_subset_ball (min_le_left _ _) hz
  have hzS := Metric.ball_subset_ball (min_le_right _ _) hz
  have hzBox : (t,w t,z) ∈ Metric.ball ((0,k,k,k) : Param) S := by
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hT) (max_lt (Metric.mem_ball.mp hW)
      (Metric.mem_ball.mp hzS))
  have hzg := hBox (t,w t,z) hzBox
  change (depths (t,x t),dir t) ∈ cappedUnitDirections ∧
    H t (depths (t,x t),dir t) = Q t at hxOpt
  obtain ⟨y,hy,hyQ,_,_,hLoc,_⟩ := hModel htt
  obtain ⟨hyDepth,hyAxis,_⟩ := hInv htt (depths (t,x t),dir t) hxOpt.1 hxOpt.2 y hy hyQ
  have hxEq : scaledDepth t y.1 = x t := by
    rw [show y.1 = depths (t,x t) from hyDepth]
    apply Prod.ext <;> dsimp [depths,scaledDepth] <;> field_simp [htt.ne'] <;> ring
  obtain ⟨hzFeas,hEst⟩ := hLoc z hzR hOrd (dir t) hxOpt.1.2
  have hDet : directionDet y.2 (dir t) = 0 := by
    rcases hyAxis with hyAxis | hyAxis <;> rw [hyAxis] <;> unfold directionDet <;> simp <;> ring
  change |(H t (depths (t,z),dir t)-Q t)/t^2 -
      ((movingGradient rho ((t,w t),scaledDepth t y.1)).2*(z.2-z.1)+
       5*anchorScaleCoefficient rho 1*(z.1-(scaledDepth t y.1).1)^2+
       radialCoefficient rho rho 1*(z.2-(scaledDepth t y.1).2)^2+
        G*(directionDet y.2 (dir t)/t)^2)| ≤
      η*((z.1-(scaledDepth t y.1).1)^2+((z.2-(scaledDepth t y.1).2)^2)+
        (directionDet y.2 (dir t)/t)^2) at hEst
  have hExact := exact_normalized_reference_excess hRho hRoot htt hCap.1 hCap.2
    hxg.1 hzg.1 hxOpt.1.1 hzFeas.1 hxg.2.2 hzg.2.2
  change (H t (depths (t,z),dir t)-H t (depths (t,x t),dir t))/t^2 =
    normalizedReferenceExcess rho (w t) (t,x t,z) at hExact
  rw [hxOpt.2] at hExact
  simpa only [hExact,hxEq,hDet,zero_div,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using hEst

theorem variable_chosen_contact_reference {rho k : ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {w : ℝ → ℝ} (hw : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 k)) :
    ∃ x : ℝ → ℝ × ℝ, Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ),
        let dir := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
        (depths (t,x t),dir) ∈ cappedUnitDirections ∧
          contactHessian rho (t,w t) (depths (t,x t),dir) = contactInfimum rho (t,w t) := by
  subst k
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  let F := 𝓝[>] (0:ℝ)
  let H (t : ℝ) := contactHessian rho (t,w t)
  let Q (t : ℝ) := contactInfimum rho (t,w t)
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hPath := ht.prodMk_nhds hw
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  obtain ⟨hRho,_,_,_,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  obtain ⟨_,_,_,_,_,hAttain,_⟩ := moving_cap_contact_multiplier hRoot
  have hExists : ∀ᶠ t in F, ∃ y ∈ cappedUnitDirections, H t y = Q t := by
    filter_upwards [hPos,hPath.eventually hAttain] with t ht h
    obtain ⟨y,hy,hQ,_⟩ := h ht
    exact ⟨y,hy,hQ⟩
  classical
  let y (t : ℝ) := if h : ∃ y ∈ cappedUnitDirections, H t y = Q t
    then h.choose else ((0,0),(0,0))
  have hY : ∀ᶠ t in F, y t ∈ cappedUnitDirections ∧ H t (y t) = Q t := by
    filter_upwards [hExists] with t ht
    simpa only [y,dite_eq_left ht] using ht.choose_spec
  let x (t : ℝ) := scaledDepth t (y t).1
  have hX : Tendsto x F (𝓝 (k,k)) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    filter_upwards [hPos,hY,hPath.eventually (moving_sublevels_localize hRoot δ hδ)]
      with t ht hy hLoc
    exact Metric.mem_ball.mp (hLoc ht _ hy.1 (hy.2.trans_lt
      (lt_add_of_pos_right _ (pow_pos ht 5))))
  refine ⟨x,hX,?_⟩
  filter_upwards [hPos,hY,hPath.eventually (capAt_admissible hRho),
    (ht.prodMk_nhds (hw.prodMk_nhds hX)).eventually (variable_depth_geometry hRho hk)] with
    t ht hy hCap hGeom
  obtain ⟨hxR,_,hxSep⟩ := hGeom
  have hDepth : depths (t,x t) = (y t).1 := scaledDepth_inverse ht.ne' (y t).1
  have hFeas : depths (t,x t) ∈ depthTriangle 1 := hDepth.symm ▸ hy.1.1
  have hProduct : capAt rho (t,w t)*(1-t*w t) = rho := div_mul_cancel₀ _ hCap.2.ne'
  let dir := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
  obtain ⟨hd,hdVal,hdMin⟩ := reduced_moving_exact hCap.1 ht hCap.2 hRho.2
    hProduct hRoot hxR hFeas hxSep
  refine ⟨⟨hFeas,hd⟩,?_⟩
  apply le_antisymm
  · have hMin := (hdMin (y t).2 hy.1.2).1
    change H t (depths (t,x t),dir) = _ at hdVal
    rw [← hdVal] at hMin
    change H t (depths (t,x t),dir) ≤ H t (depths (t,x t),(y t).2) at hMin
    rw [hDepth] at hMin
    change H t (depths (t,x t),dir) ≤ Q t
    rw [hDepth]
    exact hMin.trans_eq hy.2
  · exact csInf_le (hessian_bddBelow hRoot hCap.1 ht) ⟨_,⟨hFeas,hd⟩,rfl⟩

theorem cap_rotation_separation_limit {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    let o : CapRotation := (0,k,(k,k),(k,k))
    ContinuousAt (capRotationSeparation rho) o ∧
      capRotationSeparation rho o = jointSeparation rho (0,k,k) := by
  intro o
  let base : Param := (0,k,k,k)
  let ref (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.1)
  let sample (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.2)
  have hRef : Continuous ref := by unfold ref; fun_prop
  have hSample : Continuous sample := by unfold sample; fun_prop
  obtain ⟨_,hS,hSPos,hE⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk.ne'
  have hSep : ContDiffAt ℝ 3 (capSep rho) base := hS
  have hMix : ContDiffAt ℝ 3 (capMix rho) base := moving_joint_mixed_smooth hRho hk.ne'
  have hGain : ContDiffAt ℝ 3 (capGain rho) base := hE
  have ht : ContDiffAt ℝ 3 (fun p : Param => p.1) base := by fun_prop
  have hGap : ContDiffAt ℝ 3 (axisGap rho) base := hSep.add ((ht.pow 4).mul hGain)
  have hGapPos : 0 < axisGap rho base := by simpa [axisGap,capSep,base] using hSPos
  have hLenPos : 0 < axisLength rho base := Real.sqrt_pos.2
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hGapPos))
  have hLen : ContDiffAt ℝ 3 (axisLength rho) base :=
    ((((ht.pow 2).mul hMix).pow 2).add (hGap.pow 2)).sqrt (ne_of_gt
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hGapPos)))
  have hU : ContinuousAt (axisScaledMean rho) base :=
    (hMix.neg.div hLen hLenPos.ne').continuousAt
  have hV : ContinuousAt (axisGapCoord rho) base :=
    (hGap.div hLen hLenPos.ne').continuousAt
  have hT : ContinuousAt (fun p : CapRotation => p.1^2) o := continuous_fst.continuousAt.pow 2
  have hUr := hT.mul (hU.comp_of_eq hRef.continuousAt (show ref o = base from rfl))
  have hVr := hV.comp_of_eq hRef.continuousAt (show ref o = base from rfl)
  have hSs := hSep.continuousAt.comp_of_eq hSample.continuousAt (show sample o = base from rfl)
  have hMs := hT.mul (hMix.continuousAt.comp_of_eq hSample.continuousAt (show sample o = base from rfl))
  refine ⟨?_,?_⟩
  · exact (hSs.mul ((hVr.pow 2).sub (hUr.pow 2))).sub
      (((continuousAt_const (y := (4:ℝ))).mul hMs |>.mul hUr).mul hVr)
  · exact (rotated_separation_extension (q := k) hRho hk.ne' hk.ne').2


theorem variable_centered_mix_error {rho k R : ℝ}
    (hRoot : anchorRadialNumerator rho = 0) (hRho : rho ∈ Ioo 0 1)
    (hk : 0 < k) (hR : 0 ≤ R)
    {x : ℝ → ℝ × ℝ} (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    {w : ℝ → ℝ} (hw : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 k))
    {s : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v : ℝ × ℝ, ‖v‖ ≤ R →
      |scaledRotatedMixed rho (w t) (t,x t,s t • v+x t)/s t -
        2*radialCoefficient rho rho 1*k*v.2| ≤ η*‖v‖ := by
  let c := -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2))
  obtain ⟨δ,hδ,hDiff⟩ := cap_rotation_sample_difference hRho hk η hη
  have hC : c = 2*radialCoefficient rho rho 1 := by
    have h := radial_mixed_identity hRoot hRho
    dsimp only [c]
    rw [← neg_div]
    convert h using 1
    ring
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hGeo := (ht.prodMk_nhds (hw.prodMk_nhds hx)).eventually (variable_depth_geometry hRho hk)
  filter_upwards [hGeo,hS,hw.eventually (Metric.ball_mem_nhds k hδ),
    uniform_centered_depth_neighborhood hx hs hR hδ] with t hGeo hSt hW hBall
  intro v hv
  have hZero := scaled_rotated_mixed_at_ref hGeo.2.2
  have hShift : (s t • v+x t)-x t = s t • v := add_sub_cancel_right _ _
  obtain ⟨hRef,hZ⟩ := hBall v hv
  have hLift (z : ℝ × ℝ) (h : (t,x t,z) ∈ Metric.ball ((0,(k,k),(k,k)) : MixedParam) δ) :
      (t,w t,x t,z) ∈ Metric.ball ((0,k,(k,k),(k,k)) : CapRotation) δ := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at h
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
    exact max_lt h.1 (max_lt (Metric.mem_ball.mp hW) h.2)
  have h := hDiff t (w t) (x t) (s t • v+x t) (hLift _ hRef) (hLift _ hZ) hSt v hShift
  change |(scaledRotatedMixed rho (w t) (t,x t,s t • v+x t) -
    scaledRotatedMixed rho (w t) (t,x t,x t))/s t - k*c*v.2| ≤ _ at h
  rw [hZero,sub_zero,hC,mul_comm k] at h
  exact h


end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry
