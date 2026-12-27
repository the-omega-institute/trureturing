import D5.S0.Computability.BinaryMachine.ControlQuotient
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.BinaryMachine.ControlQuotient

open _root_.Complexity (Machine Tape)
open _root_.D5.S0.Computability.BinaryMachine.ControlQuotient
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev Params := Σ m : Machine, Σ _ : Nat, Fin (m.states + 1)

private abbrev readoutSignature : Signature :=
  signature Params (fun _ => Tape) (fun _ => Option (Bool × Tape))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p t => Complexity.run p.1 p.2.1 ⟨p.2.2, t⟩)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (last : Nat) (m : Machine) (table : QuotientTable m last)
      (fuel : Nat) (q : Fin (m.states + 1)) (t : Tape), table.live q →
    Complexity.run (quotientMachine m table) fuel ⟨table.image q, t⟩ =
      O.readout () ⟨m, fuel, q⟩ t

private def stop : Machine where
  states := 0
  start := 0
  code _ _ := .halt true

private def stopTable : QuotientTable stop 0 where
  live := fun _ => True
  image := fun _ => 0
  representative := fun _ => 0
  startLive := trivial
  startZero := rfl
  closed := by
    intro q _ a w d next h
    cases h
  agrees := by
    intro q _ a
    rfl

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad := law 0 stop stopTable 1 0 (Tape.ofInput []) trivial
  change some (true, Tape.ofInput []) = none at bad
  cases bad

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨stop, 1, 0⟩, Tape.ofInput [false], Tape.ofInput [true], ?_⟩
  intro bad
  change some (true, Tape.ofInput [false]) = some (true, Tape.ofInput [true]) at bad
  cases bad

def family : Registration arena (type_of% @run_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@run_eq, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_eq) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.BinaryMachine.ControlQuotient.run_eq.audit
  realizationName := `Reg.D5.S0.Computability.BinaryMachine.ControlQuotient.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p t => Complexity.run p.1 p.2.1 ⟨p.2.2, t⟩) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.BinaryMachine.ControlQuotient
    definition := none
    coordinates := #[1, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S0.Computability.BinaryMachine.ControlQuotient
