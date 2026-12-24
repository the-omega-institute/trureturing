import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchUniformProfile
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the signed-chart branch-disagreement event as a readout. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open QuarticDepthInfima WeightedCappedLimit
open MovingCapWeakGap ContactProfile ContactCurve ContactJointDirection ContactSlope
open ContactSublevelVolume ContactSignedDensity ContactBranchDisagreementCoefficient
open ContactBranchSmallExcess
open ContactBranchUniformProfile

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
namespace ContactBranchUniformProfile

private abbrev Input := ℝ × ℝ × ℝ × (ℝ × ℝ) × ℝ

private abbrev Event := Set ((ℝ × ℝ) × ℝ)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Input) (fun _ => Event)

private noncomputable def actual : Realization signature :=
  realize signature
    (fun _ _ (rho, k, ε, d, t) => branchDisagreementEvent rho k ε d t)
    (fun e => nomatch e)

private noncomputable def constantReadout : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private noncomputable def uniformArena : Arena where
  signature := signature
  Law model :=
    let read := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p ∧
          ∀ z ∈ cappedUnitDirections, contactHessian rho p z = contactInfimum rho p →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ {t s w : ℝ}, 0 < t → t < δ →
        0 < s → s < δ → |w-k| < δ →
        ∀ {y : (ℝ × ℝ) × (ℝ × ℝ)}, y ∈ cappedUnitDirections →
          contactHessian rho (t,w) y = contactInfimum rho (t,w) →
          let q := (w-W t)/s
          (1+max 0 (-q))*|((volume (read (rho,w,s^2,y.2,t))).toReal /
            (t*s^3))-contactProfileMass H D k G q| < ε

private theorem positive_volume_readout (model : Realization signature) (law : uniformArena.Law model) :
    ∃ input : Input, 0 < (volume (model.readout () () input)).toReal := by
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  let H := 5*anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  let G := jointSeparation rho (0,k,k)
  obtain ⟨hRho,hA,_,hD,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  change 0 < D at hD
  have hH : 0 < H := by dsimp [H]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hG
  have hHalf := weighted_half_ellipse_integral hH hD
  let c := contactProfileMass H D k G 0
  have hMass : c = (8*D*k/G)*(2/(3*D*√H)) := by
    change (8*D*k/G)*(∫ p : ℝ × ℝ, if p.1-p.2 ≤ max 0 0 ∧
      H*p.1^2+D*p.2^2+2*(H*D/(H+D))*max 0 (-0)*(p.2-p.1)<1 then |p.2| else 0) = _
    simp only [max_self,sub_nonpos,neg_zero,mul_zero,zero_mul,add_zero]
    rw [hHalf]
  have hc : 0 < c := by rw [hMass]; positivity
  obtain ⟨W,hW0,hWD,hContact,hUniform⟩ := law (rho := rho) hRoot
  change W 0 = k at hW0
  obtain ⟨δ,hδ,hBound⟩ := hUniform (c/2) (half_pos hc)
  let F := 𝓝[>] (0:ℝ)
  have hId : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hW : Tendsto W F (𝓝 k) := by
    rw [← hW0]
    exact hWD.continuousAt.continuousWithinAt
  have hClose : ∀ᶠ t in F, |W t-k| < δ := by
    have h := Metric.tendsto_nhds.1 hW δ hδ
    simpa only [Real.dist_eq] using h
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hObs : ∀ᶠ t : ℝ in F, 0 < t → ∃ y ∈ cappedUnitDirections,
      contactHessian rho (t,W t) y = contactInfimum rho (t,W t) := by
    filter_upwards [(hId.prodMk_nhds hW).eventually hContact] with t h ht
    obtain ⟨y,hy,hQ,_⟩ := h ht
    exact ⟨y,hy,hQ⟩
  obtain ⟨t,⟨⟨ht,htδ⟩,hw⟩,hAttain⟩ :=
    (((hPos.and (hId.eventually (Iio_mem_nhds hδ))).and hClose).and hObs).exists
  obtain ⟨y,hy,heq⟩ := hAttain ht
  have h := hBound ht htδ ht htδ hw hy heq
  dsimp only at h
  simp only [sub_self,zero_div,neg_zero,max_self,add_zero,one_mul] at h
  change |(volume (model.readout () () (rho,W t,t^2,y.2,t))).toReal/(t*t^3)-c| < c/2 at h
  have hp : 0 < (volume (model.readout () () (rho,W t,t^2,y.2,t))).toReal/(t*t^3) := by
    linarith only [(abs_lt.mp h).1,hc]
  exact ⟨(rho,W t,t^2,y.2,t),(div_pos_iff_of_pos_right (mul_pos ht (pow_pos ht 3))).mp hp⟩

private theorem uniform_constant_rejected : ¬ uniformArena.Law constantReadout := by
  intro law
  obtain ⟨input,hInput⟩ := positive_volume_readout constantReadout law
  change 0 < (volume (∅ : Event)).toReal at hInput
  simp only [measure_empty,ENNReal.toReal_zero,lt_irrefl] at hInput

private theorem dependent : ObservationalDependence signature actual := by
  intro i
  cases i
  obtain ⟨input,hInput⟩ := positive_volume_readout actual (@uniform_contact_branch_profile)
  refine ⟨(), input, (0,0,0,(0,0),0), ?_⟩
  intro h
  have hEmpty : actual.readout () () (0,0,0,(0,0),0) = ∅ := by
    ext z
    simp [actual, realize, branchDisagreementEvent, branchGate, restoredDepth,
      contactSamples, depthTriangle]
  rw [h, hEmpty, measure_empty, ENNReal.toReal_zero] at hInput
  exact (lt_irrefl 0) hInput

noncomputable def uniformFamily :
    Registration uniformArena (type_of% @uniform_contact_branch_profile) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@uniform_contact_branch_profile, constantReadout, uniform_constant_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity uniformArena.Law
    actual constantReadout uniform_constant_rejected
  dependence := dependent

set_option linter.style.longLine false in
noncomputable def uniformAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@uniform_contact_branch_profile) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchUniformProfile.uniform_contact_branch_profile.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchUniformProfile.uniformFamily
  realizationSource := none
  generated := false
  arena := .source ⟨uniformArena⟩
  objectArena := .source ⟨uniformArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source uniformArena ⟨uniformFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchUniformProfile
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContactBranchUniformProfile
end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
