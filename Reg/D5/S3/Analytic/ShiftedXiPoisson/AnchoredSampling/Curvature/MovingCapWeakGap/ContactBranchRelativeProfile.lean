import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchRelativeProfile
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
open ContactBranchUniformProfile ContactBranchRelativeProfile

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
namespace ContactBranchRelativeProfile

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

private noncomputable def relativeArena : Arena where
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
      (∀ L, 0 < contactProfileMass H D k G L) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ {t s w : ℝ}, 0 < t → t < δ →
        0 < s → s < δ → |w-k| < δ →
        ∀ {y : (ℝ × ℝ) × (ℝ × ℝ)}, y ∈ cappedUnitDirections →
          contactHessian rho (t,w) y = contactInfimum rho (t,w) →
          let q := (w-W t)/s
          let E := read (rho,w,s^2,y.2,t)
          |(volume E).toReal/(t*s^3)/contactProfileMass H D k G q-1| < ε

private theorem positive_volume_readout (model : Realization signature) (law : relativeArena.Law model) :
    ∃ input : Input, 0 < (volume (model.readout () () input)).toReal := by
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  let H := 5*anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  let G := jointSeparation rho (0,k,k)
  obtain ⟨W,hW0,hWD,hContact,hProfilePos,hUniform⟩ := law (rho := rho) hRoot
  change W 0 = k at hW0
  obtain ⟨δ,hδ,hBound⟩ := hUniform (1/2) (by norm_num)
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
  simp only [sub_self,zero_div] at h
  change |(volume (model.readout () () (rho,W t,t^2,y.2,t))).toReal /
    (t*t^3)/contactProfileMass H D k G 0-1| < 1/2 at h
  have hp : 0 < (volume (model.readout () () (rho,W t,t^2,y.2,t))).toReal/
      (t*t^3)/contactProfileMass H D k G 0 := by
    linarith only [(abs_lt.mp h).1]
  have hNorm := (div_pos_iff_of_pos_right (hProfilePos 0)).mp hp
  exact ⟨(rho,W t,t^2,y.2,t),(div_pos_iff_of_pos_right (mul_pos ht (pow_pos ht 3))).mp hNorm⟩

private theorem relative_constant_rejected : ¬ relativeArena.Law constantReadout := by
  intro law
  obtain ⟨input,hInput⟩ := positive_volume_readout constantReadout law
  change 0 < (volume (∅ : Event)).toReal at hInput
  simp only [measure_empty,ENNReal.toReal_zero,lt_irrefl] at hInput

private theorem dependent : ObservationalDependence signature actual := by
  intro i
  cases i
  obtain ⟨input,hInput⟩ := positive_volume_readout actual (@uniform_contact_branch_relative_error)
  refine ⟨(), input, (0,0,0,(0,0),0), ?_⟩
  intro h
  have hEmpty : actual.readout () () (0,0,0,(0,0),0) = ∅ := by
    ext z
    simp [actual, realize, branchDisagreementEvent, branchGate, restoredDepth,
      contactSamples, depthTriangle]
  rw [h, hEmpty, measure_empty, ENNReal.toReal_zero] at hInput
  exact (lt_irrefl 0) hInput

noncomputable def relativeFamily :
    Registration relativeArena (type_of% @uniform_contact_branch_relative_error) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@uniform_contact_branch_relative_error, constantReadout, relative_constant_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity relativeArena.Law
    actual constantReadout relative_constant_rejected
  dependence := dependent

set_option linter.style.longLine false in
noncomputable def relativeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@uniform_contact_branch_relative_error) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchRelativeProfile.uniform_contact_branch_relative_error.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchRelativeProfile.relativeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨relativeArena⟩
  objectArena := .source ⟨relativeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source relativeArena ⟨relativeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchRelativeProfile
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

namespace SaturationReadout

private abbrev Input := ℝ × ℝ × ℝ × ℝ × ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Input) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ (H,D,k,G,L) => contactProfileMass H D k G L) (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let read := model.readout () ()
    ∀ {H D k G L M : ℝ}, 0 < H → 0 < D → 0 < k → 0 < G → L < M →
      (read (H,D,k,G,L) = read (H,D,k,G,M) ↔ √(1/H+1/D) ≤ L)

private theorem unsaturated_mass {model : Realization signature} (law : arena.Law model) :
    model.readout () () (1,1,1,1,0) ≠ model.readout () () (1,1,1,1,1) := by
  intro hEq
  have h := (law (H := 1) (D := 1) (k := 1) (G := 1) (L := 0) (M := 1)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one).mp hEq
  have hPos : 0 < √(1/(1:ℝ)+1/1) := by positivity
  exact (not_lt_of_ge h) hPos

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  exact unsaturated_mass h rfl

private theorem dependent : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(),(1,1,1,1,0),(1,1,1,1,1),unsaturated_mass (@contact_profile_eq_iff_saturated)⟩

noncomputable def saturationFamily : Registration arena
    (type_of% @contact_profile_eq_iff_saturated) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@contact_profile_eq_iff_saturated,zeroReadout,zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependent

set_option linter.style.longLine false in
noncomputable def saturationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@contact_profile_eq_iff_saturated) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchRelativeProfile.contact_profile_eq_iff_saturated.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchRelativeProfile.SaturationReadout.saturationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨saturationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchRelativeProfile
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

end SaturationReadout



end ContactBranchRelativeProfile
end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
