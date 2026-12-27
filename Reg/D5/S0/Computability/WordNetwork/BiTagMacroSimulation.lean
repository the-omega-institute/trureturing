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

namespace Continuation

private abbrev readoutSignature : Signature :=
  signature Configuration (fun _ => Nat) (fun _ => Option Configuration)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ c ticks => afterMoves ticks c) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {q h : Nat} (p next : Input q h) (c : Configuration) (admitted : 2 ≤ h)
    (transition : sourceStep p = .inr next) (sync : Synchronized p c),
    ∃ fuel after, 0 < fuel ∧ R.readout () c fuel = some after ∧ Synchronized next after ∧
      ∀ n, n ≤ fuel → Complexity.run biTagReference n c = none

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  let p : Input 1 2 := ⟨fun _ _ => .one 0 1, [0], 1, [], Or.inl (by simp), 0⟩
  let next : Input 1 2 :=
    { p with beforeTag := [], afterTag := [0], hasLetter := Or.inr (by simp) }
  have step : sourceStep p = .inr next := rfl
  obtain ⟨_, after, _, impossible, _⟩ :=
    law p next (load p) (by decide) step (load_synchronized p)
  change (none : Option Configuration) = some after at impossible
  cases impossible

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  let c : Configuration := ⟨5, ⟨[], []⟩⟩
  refine ⟨c, 0, 1, ?_⟩
  change some c ≠ (none : Option Configuration)
  intro impossible
  cases impossible

def family : Registration arena (type_of% @source_continuation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@source_continuation, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := depends

def continuationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@source_continuation) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagMacroSimulation.source_continuation.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagMacroSimulation.Continuation.family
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
    (fun _ c ticks => afterMoves ticks c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagMacroSimulation
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Continuation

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
  readout := some (realize readoutSignature
    (fun _ c ticks => Complexity.run biTagReference ticks c) (fun e => nomatch e))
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

private def noObservation : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev observationArena : Arena where
  signature := readoutSignature
  Law R := ∀ {q n : Nat} (p : Input q (n + 2)) (c : Configuration)
    (sync : Synchronized p c) (tag : Fin (n + 2)) (letters : List (Fin q)),
    (∃ fuel, runSource sourceStep fuel p = some ([], tag, letters)) ↔
    ∃ ticks tape, R.readout () c ticks = some (true, tape) ∧
      BiTagTerminalReadout.decode q (n + 2) tape = some (tag, letters)

private theorem observation_erased_fails : ¬ observationArena.Law noObservation := by
  intro law
  obtain ⟨_, tape, impossible, _⟩ :=
    (law stoppedInput (load stoppedInput) (load_synchronized stoppedInput) 1 [0]).mp
      ⟨1, sourceStopped⟩
  change (none : Option (Bool × Complexity.Tape)) = some (true, tape) at impossible
  cases impossible

def observationFamily : Registration observationArena (type_of% @source_observation_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@source_observation_iff, noObservation, observation_erased_fails⟩
  sensitivity := sensitivity observationArena.Law actual noObservation observation_erased_fails
  dependence := depends

def referenceObservationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@source_observation_iff) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagMacroSimulation.source_observation_iff.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagMacroSimulation.Reference.observationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨observationArena⟩
  objectArena := .source ⟨observationArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source observationArena ⟨observationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ c ticks => Complexity.run biTagReference ticks c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagMacroSimulation
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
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
  realize readoutSignature (fun _ p ticks => _root_.D5.S0.Computability.WordNetwork.run (compile biTagReference (by decide)) ticks
      (encodeConfig biTagReference (by decide) (load p.2.2))) (fun e => nomatch e)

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
  change none = _root_.D5.S0.Computability.WordNetwork.run (compile biTagReference (by decide)) ticks
    (encodeConfig biTagReference (by decide) (load stoppedInput)) at same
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
  readout := some (realize readoutSignature
    (fun _ p ticks => _root_.D5.S0.Computability.WordNetwork.run
      (compile biTagReference (by decide)) ticks
      (encodeConfig biTagReference (by decide) (load p.2.2))) (fun e => nomatch e))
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

private def noObservation : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev observationArena : Arena where
  signature := readoutSignature
  Law R := ∀ {q n : Nat} (p : Input q (n + 2)) (tag : Fin (n + 2)) (letters : List (Fin q)),
    (∃ fuel, runSource sourceStep fuel p = some ([], tag, letters)) ↔
    ∃ ticks tape, R.readout () ⟨q, n, p⟩ ticks = some (.inr (true, tape)) ∧
      BiTagTerminalReadout.decodeWords q (n + 2) tape = some (tag, letters)

private theorem observation_erased_fails : ¬ observationArena.Law noObservation := by
  intro law
  obtain ⟨_, tape, impossible, _⟩ := (law stoppedInput 1 [0]).mp ⟨1, sourceStopped⟩
  change (none : Option (Fault ⊕ (Bool × Tape))) = some (.inr (true, tape)) at impossible
  cases impossible

def observationFamily :
    Registration observationArena (type_of% @encoded_load_observation_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@encoded_load_observation_iff, noObservation, observation_erased_fails⟩
  sensitivity := sensitivity observationArena.Law actual noObservation observation_erased_fails
  dependence := depends

def compiledObservationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@encoded_load_observation_iff) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagMacroSimulation.encoded_load_observation_iff.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagMacroSimulation.Compiled.observationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨observationArena⟩
  objectArena := .source ⟨observationArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source observationArena ⟨observationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p ticks => _root_.D5.S0.Computability.WordNetwork.run
      (compile biTagReference (by decide)) ticks
      (encodeConfig biTagReference (by decide) (load p.2.2))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagMacroSimulation
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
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
