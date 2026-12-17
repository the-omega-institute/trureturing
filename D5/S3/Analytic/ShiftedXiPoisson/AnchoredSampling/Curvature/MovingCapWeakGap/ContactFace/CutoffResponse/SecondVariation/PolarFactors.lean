/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/PolarFactors
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Twice differentiable radial endpoints and polar integrand factors. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeCoefficient
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.RadialSublevel
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CompactIntegral

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarFactors

section
noncomputable section

open Set Filter Topology
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open JointDirectionReduction
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit QuarticDepthInfima
open MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactBranchJointGeometry MovingCapWeakGap.ContactBranchActiveRateGeometry
open MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactFace.UpperFaceMinimum

open Filter MeasureTheory Metric Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CompactIntegral
open scoped Topology ContDiff

open Real MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
open MovingCapWeakGap.ContactCurve
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.ProfileRegularity

private theorem eigenvalueGap_smooth_four {rho k : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    ContDiffAt ℝ 4 (eigenvalueGap rho) (0,k,k,k) := by
  let o : Param := (0,k,k,k)
  obtain ⟨hSep,hM,_,_⟩ := axis_coordinates_smooth_four hRho hk
  obtain ⟨_,_,hSepPos,_⟩ := moving_joint_profile_smooth_four (w := k) (q := k) hRho hk
  have hTime : ContDiffAt ℝ 4 (fun p : Param => p.1) o := by fun_prop
  have hArg : 0 < (capSep rho o)^2 + 4*(o.1^2*capMix rho o)^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hSepPos) (by positivity)
  unfold eigenvalueGap
  exact ((hSep.pow 2).add (contDiffAt_const.mul (((hTime.pow 2).mul hM).pow 2))).sqrt hArg.ne'

private theorem referenceSmooth_four {rho k : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    ContDiffAt ℝ 4 (fun p : CapRotation =>
      normalizedReferenceExcess rho p.2.1 (p.1,p.2.2.1,p.2.2.2))
      (0,k,(k,k),(k,k)) := by
  let p₀ : CapRotation := (0,k,(k,k),(k,k))
  let ref (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.1)
  let sample (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.2)
  have hRef : ContDiffAt ℝ 4 ref p₀ := by unfold ref; fun_prop
  have hSample : ContDiffAt ℝ 4 sample p₀ := by unfold sample; fun_prop
  obtain ⟨_,_,hU,hV⟩ := axis_coordinates_smooth_four hRho hk
  obtain ⟨hProfile,_,_,_⟩ := moving_joint_profile_smooth_four (w := k) (q := k) hRho hk
  have hGap := eigenvalueGap_smooth_four hRho hk
  have hScale : ContDiffAt ℝ 4 (fun p : CapRotation => p.1^2) p₀ := by fun_prop
  have hContrast :=
    (((hU.comp p₀ hSample).mul (hV.comp p₀ hRef)).sub
      ((hV.comp p₀ hSample).mul (hU.comp p₀ hRef))).pow 2
  exact ((hProfile.comp p₀ hSample).sub (hProfile.comp p₀ hRef)).add
    ((hScale.mul (hGap.comp p₀ hSample)).mul hContrast)

theorem actual_energy_has_second_order_hessian_average {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) (q : ℝ × ℝ) :
    ContDiffAt ℝ 2 (fun p : ChartParameter =>
      ∫ s in (0:ℝ)..1, (1-s) *
        fderiv ℝ (fderiv ℝ (referenceEnergy rho)) (sampleSegment (p,s))
          (sampleDisplacement (p,s)) (sampleDisplacement (p,s))) ((0,k,k,k),0,q) := by
  refine contDiffAt_two_interval_average_of_joint
    (F := fun p : ChartParameter × ℝ => (1-p.2) *
      fderiv ℝ (fderiv ℝ (referenceEnergy rho)) (sampleSegment p)
        (sampleDisplacement p) (sampleDisplacement p)) ?_
  intro s hs
  let o : ChartParameter × ℝ := (((0,k,k,k),0,q),s)
  have hSegment : ContDiffAt ℝ 2 sampleSegment o := by
    unfold sampleSegment sampleBase
    fun_prop
  have hSegment_zero : sampleSegment o = (0,k,(k,k),(k,k)) := by
    simp [sampleSegment,sampleBase,o]
  have hDirection : ContDiffAt ℝ 2 sampleDisplacement o := by
    unfold sampleDisplacement
    fun_prop
  have hEnergy : ContDiffAt ℝ 4 (referenceEnergy rho) (sampleSegment o) := by
    rw [hSegment_zero]
    exact referenceSmooth_four hRho hk
  have hHessian : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ (referenceEnergy rho))) (sampleSegment o) :=
    (hEnergy.fderiv_right (m := 3) (by norm_num)).fderiv_right (by norm_num)
  have hS : ContDiffAt ℝ 2 (fun p : ChartParameter × ℝ => 1-p.2) o := by fun_prop
  exact hS.mul (((hHessian.comp o hSegment).clm_apply hDirection).clm_apply hDirection)

private theorem actual_mixed_has_second_order_derivative_average {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) (q : ℝ × ℝ) :
    ContDiffAt ℝ 2 (fun p : ChartParameter =>
      ∫ s in (0:ℝ)..1,
        fderiv ℝ (capRotationMixed rho) (sampleSegment (p,s))
          (sampleDisplacement (p,s))) ((0,k,k,k),0,q) := by
  refine contDiffAt_two_interval_average_of_joint
    (F := fun p : ChartParameter × ℝ => fderiv ℝ (capRotationMixed rho)
      (sampleSegment p) (sampleDisplacement p)) ?_
  intro s hs
  let o : ChartParameter × ℝ := (((0,k,k,k),0,q),s)
  have hSegment : ContDiffAt ℝ 2 sampleSegment o := by
    unfold sampleSegment sampleBase
    fun_prop
  have hSegment_zero : sampleSegment o = (0,k,(k,k),(k,k)) := by
    simp [sampleSegment,sampleBase,o]
  have hDirection : ContDiffAt ℝ 2 sampleDisplacement o := by
    unfold sampleDisplacement
    fun_prop
  have hMixed : ContDiffAt ℝ 3 (capRotationMixed rho) (sampleSegment o) := by
    rw [hSegment_zero]
    exact cap_rotation_smooth hRho hk
  exact (((hMixed.fderiv_right (m := 2) (by norm_num)).comp o hSegment).clm_apply hDirection)

private theorem polarChart_smooth_two {H D k a : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hW : ContDiffAt ℝ 2 W 0) (hx : ContDiffAt ℝ 2 x (0,k))
    (z : ℝ × ℝ) (r : ℝ) :
    ContDiffAt ℝ 2 (polarChart (H := H) (D := D) W x) ((((0,k),a),z),r) := by
  have hTime : ContDiffAt ℝ 2 (fun u : PolarArguments => u.1.1.1.1) ((((0,k),a),z),r) := by fun_prop
  have hPar : ContDiffAt ℝ 2 (fun u : PolarArguments => u.1.1.1) ((((0,k),a),z),r) := by fun_prop
  have hW' := hW.comp ((((0,k),a),z),r) hTime
  have hx' := hx.comp ((((0,k),a),z),r) hPar
  unfold polarChart
  fun_prop (disch := assumption)

private theorem cap_rotation_separation_smooth_two {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    let o : CapRotation := (0,k,(k,k),(k,k))
    ContDiffAt ℝ 2 (capRotationSeparation rho) o ∧
      capRotationSeparation rho o = jointSeparation rho (0,k,k) := by
  intro o
  let ref (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.1)
  let sample (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.2)
  have hRef : ContDiffAt ℝ 3 ref o := by unfold ref; fun_prop
  have hSample : ContDiffAt ℝ 3 sample o := by unfold sample; fun_prop
  obtain ⟨hSep,hMix,hU,hV⟩ := axis_coordinates_smooth hRho hk.ne'
  have hT : ContDiffAt ℝ 3 (fun p : CapRotation => p.1^2) o := by fun_prop
  have hUr := hT.mul (hU.comp o hRef)
  have hVr := hV.comp o hRef
  have hSs := hSep.comp o hSample
  have hMs := hT.mul (hMix.comp o hSample)
  refine ⟨?_,?_⟩
  · have h := (hSs.mul ((hVr.pow 2).sub (hUr.pow 2))).sub
      (((contDiffAt_const (c := (4:ℝ))).mul hMs |>.mul hUr).mul hVr)
    exact h.of_le (by norm_num)
  · exact (rotated_separation_extension (q := k) hRho hk.ne' hk.ne').2

theorem actual_polar_contact_data_two
    {rho k : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k)) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let p₀ : LevelParameter := ((0,k),a)
    let chart := polarChart (H := H) (D := D) W x
    let c := mixedAverage rho ∘ chart
    let g := capRotationSeparation rho ∘ fun u => sampleSegment (chart u,1)
    let U (u : PolarArguments) := √((g u)^2+4*(u.1.1.1.1)^4*(chart u).2.1^2*(c u)^2)
    let F (u : PolarArguments) := energyAverage rho (chart u) -
      (u.1.1.1.1)^2*(2*(c u)^2/(U u+g u))*(1-u.1.2.2^2)-u.1.1.2
    ∀ (z : ℝ × ℝ) (r : ℝ),
      chart ((p₀,z),r) = ((0,k,k,k),0,(r*cos z.1/√H,r*sin z.1/√D)) ∧
      ContDiffAt ℝ 2 c ((p₀,z),r) ∧
      ContDiffAt ℝ 2 U ((p₀,z),r) ∧ U ((p₀,z),r) = jointSeparation rho (0,k,k) ∧
      ContDiffAt ℝ 2 F ((p₀,z),r) ∧ F ((p₀,z),r) = r^2-a := by
  intro H D a p₀ chart c g U F
  obtain ⟨hRho,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  let G := jointSeparation rho (0,k,k)
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk₀.ne'
    simpa [G,movingCap] using hG
  have hChart (z : ℝ × ℝ) (r : ℝ) :
      chart ((p₀,z),r) = ((0,k,k,k),0,(r*cos z.1/√H,r*sin z.1/√D)) := by
    simp [chart,polarChart,p₀,hW₀,hx₀]
  have hChartSmooth (z : ℝ × ℝ) (r : ℝ) : ContDiffAt ℝ 2 chart ((p₀,z),r) :=
    polarChart_smooth_two hW hx z r
  have hC (z : ℝ × ℝ) (r : ℝ) : ContDiffAt ℝ 2 c ((p₀,z),r) := by
    have h : ContDiffAt ℝ 2 (mixedAverage rho) (chart ((p₀,z),r)) := by
      rw [hChart]
      exact actual_mixed_has_second_order_derivative_average hRho hk₀.ne' _
    exact h.comp _ (hChartSmooth z r)
  have hg (z : ℝ × ℝ) (r : ℝ) :
      ContDiffAt ℝ 2 g ((p₀,z),r) ∧ g ((p₀,z),r) = G := by
    let lift (u : PolarArguments) := (chart u,(1:ℝ))
    have hLift : ContDiffAt ℝ 2 lift ((p₀,z),r) := (hChartSmooth z r).prodMk contDiffAt_const
    have hSeg : ContDiff ℝ 2 sampleSegment := by unfold sampleSegment sampleBase; fun_prop
    have hBase : sampleSegment (lift ((p₀,z),r)) = (0,k,(k,k),(k,k)) := by
      change sampleSegment (chart ((p₀,z),r),1) = _
      rw [hChart]
      simp [sampleSegment,sampleBase]
    have h := cap_rotation_separation_smooth_two hRho hk₀
    have hs := h.1
    change ContDiffAt ℝ 2 (capRotationSeparation rho) (0,k,(k,k),(k,k)) at hs
    rw [← hBase] at hs
    refine ⟨hs.comp ((p₀,z),r) (hSeg.contDiffAt.comp ((p₀,z),r) hLift),?_⟩
    change capRotationSeparation rho (sampleSegment (lift ((p₀,z),r))) = G
    rw [hBase]
    exact h.2
  have hU (z : ℝ × ℝ) (r : ℝ) :
      ContDiffAt ℝ 2 U ((p₀,z),r) ∧ U ((p₀,z),r) = G := by
    let u₀ := ((p₀,z),r)
    let inside (u : PolarArguments) := (g u)^2+4*(u.1.1.1.1)^4*(chart u).2.1^2*(c u)^2
    have h : inside u₀ = G^2 := by simp [inside,u₀,p₀,(hg z r).2]
    have hSmooth : ContDiffAt ℝ 2 inside u₀ := by
      have hg' := (hg z r).1
      have hc' := hC z r
      have hh := hChartSmooth z r
      unfold inside u₀
      fun_prop (disch := assumption)
    refine ⟨hSmooth.sqrt (by rw [h]; positivity),?_⟩
    change √(inside u₀) = G
    rw [h,sqrt_sq hG.le]
  have hFSmooth (z : ℝ × ℝ) (r : ℝ) : ContDiffAt ℝ 2 F ((p₀,z),r) := by
    let u₀ := ((p₀,z),r)
    have hES : ContDiffAt ℝ 2 (energyAverage rho) (chart u₀) := by
      rw [hChart]
      exact actual_energy_has_second_order_hessian_average hRho hk₀.ne' _
    have hE' := hES.comp u₀ (hChartSmooth z r)
    have hDen : U u₀+g u₀ ≠ 0 := by
      rw [(hU z r).2,(hg z r).2]
      positivity
    have hQuot := ((contDiffAt_const (c := (2:ℝ))).mul ((hC z r).pow 2)).div
      ((hU z r).1.add (hg z r).1) hDen
    have ht : ContDiffAt ℝ 2 (fun u : PolarArguments => u.1.1.1.1^2) u₀ := by fun_prop
    have hz : ContDiffAt ℝ 2 (fun u : PolarArguments => 1-u.1.2.2^2) u₀ := by fun_prop
    have hb : ContDiffAt ℝ 2 (fun u : PolarArguments => u.1.1.2) u₀ := by fun_prop
    exact (hE'.sub ((ht.mul hQuot).mul hz)).sub hb
  have hBase (z : ℝ × ℝ) (r : ℝ) : F ((p₀,z),r) = r^2-a := by
    have hE := energy_average_at_contact hRoot hk (r*cos z.1/√H,r*sin z.1/√D)
    change energyAverage rho (chart ((p₀,z),r)) -
      (p₀.1.1)^2*(2*(c ((p₀,z),r))^2/(U ((p₀,z),r)+g ((p₀,z),r)))*(1-z.2^2)-p₀.2 = _
    rw [hChart,hE]
    simp only [p₀,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,sub_zero,sub_left_inj]
    change H*(r*cos z.1/√H)^2+D*(r*sin z.1/√D)^2 = r^2
    exact D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell.ellipse_value_via_ellipse hH hD r z.1
  intro z r
  exact ⟨hChart z r,hC z r,(hU z r).1,(hU z r).2,hFSmooth z r,hBase z r⟩

end

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.RadialSublevel

private theorem smooth_unique_radial_root_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {F : X × ℝ → ℝ} {x₀ : X} {r₀ a b : ℝ}
    (hr : r₀ ∈ Ioo a b) (hF : ContDiffAt ℝ 2 F (x₀,r₀))
    (hRad : fderiv ℝ F (x₀,r₀) (0,1) ≠ 0)
    (hCont : ∀ r ∈ Icc a b, ContinuousAt F (x₀,r))
    (hZero : ∀ r ∈ Icc a b, F (x₀,r) = 0 ↔ r = r₀) :
    let R (x : X) := sSup {r ∈ Icc a b | F (x,r) = 0}
    R x₀ = r₀ ∧ ContDiffAt ℝ 2 R x₀ ∧
      ∀ᶠ x in 𝓝 x₀, R x ∈ Ioo a b ∧ F (x,R x) = 0 ∧
        ∀ r ∈ Icc a b, F (x,r) = 0 → r = R x := by
  intro R
  obtain ⟨hAt, _, hUnique⟩ :=
    smooth_unique_radial_root hr (hF.of_le (by norm_num)) hRad hCont hZero
  have hInv : (fderiv ℝ F (x₀,r₀) ∘L ContinuousLinearMap.inr ℝ X ℝ).IsInvertible :=
    scalar_isInvertible_of_apply_one_ne_zero hRad
  let root := hF.implicitFunction (by norm_num) hInv
  have hRoot₀ : root x₀ = r₀ := hF.implicitFunction_apply_self _ _
  have hRoot : ContDiffAt ℝ 2 root x₀ := hF.contDiffAt_implicitFunction _ _
  have hRootZero : ∀ᶠ x in 𝓝 x₀, F (x,root x) = 0 := by
    simpa only [(hZero r₀ (Ioo_subset_Icc_self hr)).mpr rfl] using
      hF.eventually_apply_implicitFunction (by norm_num) hInv
  have hInterior : ∀ᶠ x in 𝓝 x₀, root x ∈ Ioo a b := by
    exact hRoot.continuousAt.eventually (hRoot₀ ▸ isOpen_Ioo.mem_nhds hr)
  have hSame : R =ᶠ[𝓝 x₀] root := by
    filter_upwards [hUnique, hRootZero, hInterior] with x h hZ hI
    exact (h.2.2 (root x) (Ioo_subset_Icc_self hI) hZ).symm
  exact ⟨hAt, hRoot.congr_of_eventuallyEq hSame, hUnique⟩

end

noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.RadialSublevel
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]

theorem fixed_interval_polar_factors_at_contact_two
    {F : (P × (ℝ × ℝ)) × ℝ → ℝ} {c U : (P × (ℝ × ℝ)) × ℝ → ℝ}
    {p₀ : P} {a R J : ℝ}
    (ha : 0 < a) (hR : √a < R) (hJ : J ≠ 0)
    (hF : ∀ z ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1, ∀ r ∈ Icc (√a/2) R,
      ContDiffAt ℝ 2 F ((p₀,z),r))
    (hBase : ∀ z ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1, ∀ r : ℝ,
      F ((p₀,z),r) = r^2-a)
    (hc : ∀ z ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) (√a),
      ContDiffAt ℝ 2 c ((p₀,z),r))
    (hU : ∀ z ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) (√a),
      ContDiffAt ℝ 2 U ((p₀,z),r) ∧ U ((p₀,z),r) ≠ 0) :
    let rad (x : P × (ℝ × ℝ)) := sSup {r ∈ Icc (√a/2) R | F (x,r) = 0}
    let c₁ (x : P × PolarPoint) := c ((x.1,x.2.1,x.2.2.1),rad (x.1,x.2.1,x.2.2.1)*x.2.2.2)
    let g₁ (x : P × PolarPoint) :=
      let k := rad (x.1,x.2.1,x.2.2.1)
      4*k^2*x.2.2.2/(J*U ((x.1,x.2.1,x.2.2.1),k*x.2.2.2))
    ∀ z ∈ polarUnitBox, rad (p₀,z.1,z.2.1) = √a ∧
      ContDiffAt ℝ 2 c₁ (p₀,z) ∧ ContDiffAt ℝ 2 g₁ (p₀,z) := by
  intro rad c₁ g₁
  have hr₀ := sqrt_pos.mpr ha
  have hr := show √a ∈ Ioo (√a/2) R from ⟨half_lt_self hr₀,hR⟩
  have hrData (z : ℝ × ℝ) (hz : z ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1) :
      rad (p₀,z) = √a ∧ ContDiffAt ℝ 2 rad (p₀,z) := by
    have hSmooth := hF z hz _ (Ioo_subset_Icc_self hr)
    have hRad := smooth_radial_derivative_of_base_quadratic
      (hSmooth.differentiableAt (by simp)) (hBase z hz)
    have hZero (r : ℝ) (hr' : r ∈ Icc (√a/2) R) : F ((p₀,z),r) = 0 ↔ r = √a := by
      rw [hBase z hz, sub_eq_zero]
      have hSq : (√a)^2 = a := sq_sqrt ha.le
      have hrNonneg : 0 ≤ r := (by positivity : 0 ≤ √a/2).trans hr'.1
      constructor
      · intro he
        have hProd : (r-√a)*(r+√a) = 0 := by nlinarith only [he,hSq]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right (add_pos_of_nonneg_of_pos hrNonneg hr₀).ne')
      · rintro rfl
        exact hSq
    have h := smooth_unique_radial_root_two hr hSmooth (by rw [hRad]; positivity)
      (fun r hr' => (hF z hz r hr').continuousAt) hZero
    exact ⟨h.1,h.2.1⟩
  let project (x : P × PolarPoint) : P × (ℝ × ℝ) := (x.1,x.2.1,x.2.2.1)
  let atRadius (x : P × PolarPoint) : (P × (ℝ × ℝ)) × ℝ :=
    (project x,rad (project x)*x.2.2.2)
  have hAt (z : PolarPoint) (hz : z ∈ polarUnitBox) :
      atRadius (p₀,z) = ((p₀,z.1,z.2.1),√a*z.2.2) ∧
        ContDiffAt ℝ 2 atRadius (p₀,z) ∧ ContDiffAt ℝ 2 (rad ∘ project) (p₀,z) := by
    have hProj : ContDiffAt ℝ 2 project (p₀,z) := by unfold project; fun_prop
    obtain ⟨hR₀,hR⟩ := hrData (z.1,z.2.1) ⟨hz.1,hz.2.1⟩
    have hR' := hR.comp (p₀,z) hProj
    refine ⟨by simp [atRadius,project,hR₀],?_,hR'⟩
    exact hProj.prodMk (hR'.mul (by fun_prop : ContDiffAt ℝ 2 (fun x : P × PolarPoint => x.2.2.2) (p₀,z)))
  have hRunit (z : PolarPoint) (hz : z ∈ polarUnitBox) : √a*z.2.2 ∈ Icc (0:ℝ) (√a) :=
    ⟨mul_nonneg hr₀.le hz.2.2.1,mul_le_of_le_one_right hr₀.le hz.2.2.2⟩
  intro z hz
  obtain ⟨hAt,hAtDiff,hRadDiff⟩ := hAt z hz
  have hBox : (z.1,z.2.1) ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1 := ⟨hz.1,hz.2.1⟩
  refine ⟨(hrData _ hBox).1,?_,?_⟩
  · have h := hc (z.1,z.2.1) hBox _ (hRunit z hz)
    rw [← hAt] at h
    exact h.comp (p₀,z) hAtDiff
  · obtain ⟨hU,hU₀⟩ := hU (z.1,z.2.1) hBox _ (hRunit z hz)
    rw [← hAt] at hU hU₀
    have hNum : ContDiffAt ℝ 2 (fun x : P × PolarPoint => 4*(rad ∘ project) x^2*x.2.2.2) (p₀,z) := by
      exact (contDiffAt_const.mul (hRadDiff.pow 2)).mul
        (by fun_prop : ContDiffAt ℝ 2 (fun x : P × PolarPoint => x.2.2.2) (p₀,z))
    exact hNum.div (contDiffAt_const.mul (hU.comp (p₀,z) hAtDiff)) (mul_ne_zero hJ hU₀)
end
end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarFactors
