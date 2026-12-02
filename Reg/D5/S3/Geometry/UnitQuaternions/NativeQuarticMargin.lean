import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.NativeQuarticMargin
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.NativeQuarticMargin
open _root_.D5.S3.Geometry.UnitQuaternions.NativeQuarticMargin
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment (Gate)
abbrev tripleSig : Signature := SingleDependentReadout.signature Unit (fun _ => Triple ℝ) (fun _ => Triple ℝ)
def tripleActual : Realization tripleSig := realize tripleSig (fun _ _ n => n) (fun x => nomatch x)
def tripleErased : Realization tripleSig := realize tripleSig (fun _ _ _ => (0,0,0)) (fun x => nomatch x)
private theorem tripleDependence : ObservationalDependence tripleSig tripleActual := by
  intro _
  refine ⟨(),(0,0,0),(1,0,0),?_⟩
  intro eq
  have e := congrArg (fun n : Triple ℝ => n.1) eq
  norm_num [tripleActual,realize] at e

abbrev tripleArena : Arena where
  signature := tripleSig
  Law R := ∀ a b c : Gate,
    ((∀ n : Triple ℝ, margin*(mass n)^2 ≤ calibrated a b c n) ↔
      wins (formClass a) (formClass b) (formClass c)=true) ∧
    (∃ n : Triple ℝ, 0 < mass (R.readout () () n) ∧ calibrated a b c n ≤ margin*(mass n)^2) ∧
      Fintype.card OptimalSchedules=256

private theorem tripleFails : ¬tripleArena.Law tripleErased := by
  intro h
  obtain ⟨_,hn,_⟩ := (h default default default).2.1
  norm_num [tripleErased,realize,mass] at hn

def tripleEvidence : Registration tripleArena (type_of% (@triple_margin)) where
  actual := tripleActual
  bridge := Iff.rfl
  variation := ⟨@triple_margin,tripleErased,tripleFails⟩
  sensitivity := SingleDependentReadout.sensitivity tripleArena.Law tripleActual tripleErased tripleFails
  dependence := tripleDependence

def tripleRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@triple_margin) (Realization tripleSig) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.NativeQuarticMargin.triple_margin.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.NativeQuarticMargin.tripleEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨tripleArena⟩
  objectArena := .source ⟨tripleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tripleArena ⟨tripleEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tripleSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the direction.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.NativeQuarticMargin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



abbrev pairSig : Signature := SingleDependentReadout.signature Unit (fun _ => Triple ℤ) (fun _ => Triple ℤ)
def pairActual : Realization pairSig := realize pairSig (fun _ _ n => n) (fun x => nomatch x)
def pairErased : Realization pairSig := realize pairSig (fun _ _ _ => (0,0,0)) (fun x => nomatch x)
private theorem pairDependence : ObservationalDependence pairSig pairActual := by
  intro _
  refine ⟨(),(0,0,0),(1,0,0),?_⟩
  intro eq
  have e := congrArg (fun n : Triple ℤ => n.1) eq
  norm_num [pairActual,realize] at e

abbrev pairArena : Arena where
  signature := pairSig
  Law R := ∀ a b : Gate, ∃ v : Triple ℤ, 0 < mass (R.readout () () v) ∧
    score a (v.1,v.2.1,v.2.2)=0 ∧ score b (v.1,v.2.1,v.2.2)=0

private theorem pairFails : ¬pairArena.Law pairErased := by
  intro h
  obtain ⟨_,hn,_⟩ := h default default
  norm_num [pairErased,realize,mass] at hn

def pairEvidence : Registration pairArena (type_of% (@pair_blind)) where
  actual := pairActual
  bridge := Iff.rfl
  variation := ⟨@pair_blind,pairErased,pairFails⟩
  sensitivity := SingleDependentReadout.sensitivity pairArena.Law pairActual pairErased pairFails
  dependence := pairDependence

def pairRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pair_blind) (Realization pairSig) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.NativeQuarticMargin.pair_blind.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.NativeQuarticMargin.pairEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨pairArena⟩
  objectArena := .source ⟨pairArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairArena ⟨pairEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pairSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the direction.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.NativeQuarticMargin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



end Reg.D5.S3.Geometry.UnitQuaternions.NativeQuarticMargin
