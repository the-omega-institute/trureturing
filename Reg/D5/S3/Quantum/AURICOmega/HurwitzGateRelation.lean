import D5.S3.Quantum.AURICOmega.HurwitzGateRelation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.HurwitzGateRelation

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HurwitzGateRelation

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : Gate, Gate) (fun _ => Gate) (fun _ => Bool)

def signedReadout : Realization signature :=
  realize signature (fun _ p first => rel p.1 p.2 first) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature signedReadout := by
  intro role
  refine ⟨⟨63, 0⟩, 0, 1, ?_⟩
  change rel 63 0 0 ≠ rel 63 0 1
  decide +kernel

namespace Action

abbrev arena : Arena where
  signature := signature
  Law r := ∀ target second first,
    r.readout () ⟨target, second⟩ first = true ↔
      ∀ q, action second (action first q) = action target q

def erased : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have valid := (rel_iff_action 63 0 0).mp (by decide +kernel)
  have bad : false = true := (h 63 0 0).mpr valid
  exact Bool.noConfusion bad

def source : Registration arena (type_of% (@rel_iff_action)) where
  actual := signedReadout
  bridge := Iff.rfl
  variation := ⟨@rel_iff_action, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law signedReadout erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rel_iff_action) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.HurwitzGateRelation.rel_iff_action.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HurwitzGateRelation.Action.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p first => rel p.1 p.2 first) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HurwitzGateRelation
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Action

namespace Turns

abbrev arena : Arena where
  signature := signature
  Law r := ∀ target second first, r.readout () ⟨target, second⟩ first = true →
    leftTurn target = leftTurn second + leftTurn first ∧
      rightTurn target = rightTurn second + rightTurn first

def saturated : Realization signature :=
  realize signature (fun _ _ _ => true) (fun e => nomatch e)

private theorem saturated_fails : ¬ arena.Law saturated := by
  intro h
  have bad := (h 0 0 0 rfl).1
  exact (by decide +kernel : leftTurn 0 ≠ leftTurn 0 + leftTurn 0) bad

def source : Registration arena (type_of% (@turns_add)) where
  actual := signedReadout
  bridge := Iff.rfl
  variation := ⟨@turns_add, saturated, saturated_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law signedReadout
    saturated saturated_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@turns_add) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.HurwitzGateRelation.turns_add.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HurwitzGateRelation.Turns.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p first => rel p.1 p.2 first) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HurwitzGateRelation
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Turns

end Reg.D5.S3.Quantum.AURICOmega.HurwitzGateRelation
