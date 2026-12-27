import D5.S0.Computability.WordNetwork.BiTagMacroSimulation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagMacroSimulation

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.BiTagMacroSimulation
open BiTagInput BiTagSource BiTagPhases
open BiTagClockwise (runSource)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private def stoppedInput : Input 1 2 :=
  ⟨fun _ _ => .one 0 1, [], 1, [0], Or.inr (by simp), 0⟩

private theorem sourceStopped :
    runSource sourceStep 1 stoppedInput = some ([], 1, [0]) := rfl

namespace Reference

private abbrev readoutSignature : Signature :=
  signature (Configuration) (fun _ => Nat) (fun _ => Option (Bool × Complexity.Tape))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ c ticks => Complexity.run biTagReference ticks c) (fun e => nomatch e)

private def replaced : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => some (false, ⟨[], []⟩)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {q n : Nat} (p : Input q (n + 2)) (c : Configuration)
    (sync : Synchronized p c) (fuel : Nat) (decision : Bool) (tape : Complexity.Tape)
    (ran : R.readout () c fuel = some (decision, tape)),
    decision = true ∧ ∃ remaining tag letters,
      runSource sourceStep remaining p = some ([], tag, letters) ∧
      BiTagTerminalReadout.decode q (n + 2) tape = some (tag, letters)

private theorem replacement_fails : ¬ arena.Law replaced := by
  intro law
  have impossible := (law stoppedInput (load stoppedInput) (load_synchronized stoppedInput)
    0 false ⟨[], []⟩ rfl).1
  cases impossible

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨ticks, tape, ran, _⟩ := (source_observation_iff stoppedInput (load stoppedInput)
    (load_synchronized stoppedInput) 1 [0]).mp ⟨1, sourceStopped⟩
  refine ⟨load stoppedInput, 0, ticks, ?_⟩
  intro same
  change none = Complexity.run biTagReference ticks (load stoppedInput) at same
  rw [ran] at same
  cases same

def family : Registration arena (type_of% @machine_halt_payload) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@machine_halt_payload, replaced, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual replaced replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@machine_halt_payload) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagMacroSimulation.machine_halt_payload.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagMacroSimulation.Reference.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagMacroSimulation
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reference

namespace Compiled

private abbrev readoutSignature : Signature :=
  signature (Σ q : Nat, Σ n : Nat, Input q (n + 2)) (fun _ => Nat) (fun _ => Option (Fault ⊕ (Bool × Tape)))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p ticks => WordNetwork.run (WordNetwork.compile biTagReference (by decide)) ticks
      (WordNetwork.encodeConfig biTagReference (by decide) (load p.2.2))) (fun e => nomatch e)

private def replaced : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => some (.inr (false, ⟨[], []⟩))) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {q n : Nat} (p : Input q (n + 2)) (ticks : Nat) (decision : Bool) (tape : Tape)
    (ran : R.readout () ⟨q, n, p⟩ ticks = some (.inr (decision, tape))),
    decision = true ∧ ∃ remaining tag letters,
      runSource sourceStep remaining p = some ([], tag, letters) ∧
      BiTagTerminalReadout.decodeWords q (n + 2) tape = some (tag, letters)

private theorem replacement_fails : ¬ arena.Law replaced := by
  intro law
  have impossible := (law stoppedInput 0 false ⟨[], []⟩ rfl).1
  cases impossible

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨ticks, tape, ran, _⟩ := (encoded_load_observation_iff stoppedInput 1 [0]).mp
    ⟨1, sourceStopped⟩
  refine ⟨⟨1, 0, stoppedInput⟩, 0, ticks, ?_⟩
  intro same
  change none = WordNetwork.run (WordNetwork.compile biTagReference (by decide)) ticks
    (WordNetwork.encodeConfig biTagReference (by decide) (load stoppedInput)) at same
  rw [ran] at same
  cases same

def family : Registration arena (type_of% @encoded_halt_payload) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@encoded_halt_payload, replaced, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual replaced replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@encoded_halt_payload) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagMacroSimulation.encoded_halt_payload.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagMacroSimulation.Compiled.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagMacroSimulation
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Compiled

end
end Reg.D5.S0.Computability.WordNetwork.BiTagMacroSimulation
