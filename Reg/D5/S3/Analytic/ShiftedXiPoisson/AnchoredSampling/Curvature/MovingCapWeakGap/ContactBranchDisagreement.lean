import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreement
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the angular readout in the branch-disagreement law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit QuarticDepthInfima
open MovingCapWeakGap.ContactSublevelVolume MovingCapWeakGap.ContactSignedDensity
open MovingCapWeakGap.ContactBranchDisagreement

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreement

private abbrev Direction := ℝ × ℝ
private abbrev Sample := (ℝ × ℝ) × ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Direction × ℝ)
    (fun _ => Direction)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ input => angleDirection input.1 input.2) (fun e => nomatch e)

private noncomputable def constantReadout : Realization signature :=
  realize signature (fun _ _ _ => (1,0)) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let read := model.readout () ()
    ∀ {rho h : ℝ}, anchorRadialNumerator rho = 0 → 0 < h →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ d : Direction, euclideanSquare d = 1 →
      ∃ q ∈ ({k+h,k+2*h} : Set ℝ),
        let H := contactHessian rho (t,k)
        let a (b : ℝ) := Real.arcsin (t*b)
        let c (b : ℝ) := Real.pi-a b
        let bound := (H (depths (t,k,q),read (d,a 1)) +
          H (depths (t,k,q),read (d,c 1)))/2
        let gate : Set Sample := {z | z.1 ∈ depthTriangle 1 ∧ H (z.1,read (d,z.2)) < bound}
        let plus := branchGate t a gate
        let minus := branchGate t c gate
        contactInfimum rho (t,k) < bound ∧
          0 < (volume : Measure Sample) ((plus \ minus) ∪ (minus \ plus))

private theorem constant_rejected : ¬ arena.Law constantReadout := by
  intro law
  dsimp only [arena] at law
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  obtain ⟨t,hAt⟩ := (law (rho := rho) (h := 1) hRoot zero_lt_one).exists
  obtain ⟨q,_,_,hVolume⟩ := hAt (1,0) (by norm_num [euclideanSquare])
  dsimp only [constantReadout,realize] at hVolume
  simp only [branchGate] at hVolume
  simpa using hVolume

private theorem dependent : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), ((1,0),0), ((0,1),0), ?_⟩
  intro h
  have hFirst := congrArg Prod.fst h
  norm_num [actual,realize,angleDirection] at hFirst

noncomputable def family :
    Registration arena (type_of% @moving_cap_contact_branches_disagree) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_contact_branches_disagree, constantReadout, constant_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual constantReadout constant_rejected
  dependence := dependent

set_option linter.style.longLine false in
noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_contact_branches_disagree) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreement.moving_cap_contact_branches_disagree.audit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreement.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreement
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreement
