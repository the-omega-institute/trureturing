import D5.S0.Rewriting.TypedSKCheckNetwork
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKCheckNetwork

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Rewriting.TypedSKCheckMachine (checker stackBudget checker_malformed)
open _root_.D5.S0.Rewriting.TypedSKCheckNetwork
open _root_.D5.S0.Rewriting.TypedSKCodec (checkInput decodeInput encodeResult)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature (List Bool) (fun _ => Nat) (fun _ => Option (Fault ⊕ (Bool × Tape)))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ input fuel => run network fuel (initial network input))
    (fun e => nomatch e)

private def exhausted : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private def forged : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => some (.inr (true, encodeTape (Complexity.Tape.ofInput []))))
    (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨fuel, tape, _, done, _, _⟩ := network_malformed [] rfl
  refine ⟨[], 0, fuel, ?_⟩
  intro same
  change none = run network fuel (initial network []) at same
  rw [done] at same
  cases same

namespace Quotient

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (fuel : Nat) (input : List Bool),
    O.readout () input fuel =
      (Complexity.runInput (Complexity.StackCompile.compile checker) fuel input).map
        (fun (b, t) => Sum.inr (b, encodeTape t))

private theorem replacement_fails : ¬ arena.Law exhausted := by
  intro law
  obtain ⟨fuel, tape, _, done, _, _⟩ := network_malformed [] rfl
  have equal := (law fuel []).trans (network_run fuel []).symm
  change none = run network fuel (initial network []) at equal
  rw [done] at equal
  cases equal

def family : Registration arena (type_of% @network_run) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@network_run, exhausted, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@network_run) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckNetwork.network_run.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckNetwork.Quotient.family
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
    (fun _ input fuel => run network fuel (initial network input)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckNetwork
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Quotient

namespace Lift

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (input : List Bool) (steps : Nat)
    (result : Bool × Complexity.StackMachine.Registers checker.stacks)
    (stackRun : Complexity.StackMachine.runInput checker steps input = some result),
    ∃ fuel tape, fuel ≤ Complexity.StackCompile.budget checker input.length steps ∧
      O.readout () input fuel = some (.inr (result.1, encodeTape tape)) ∧
      tape.output = result.2 0 ∧ tape.size ≤ input.length + 2 * fuel

private theorem replacement_fails : ¬ arena.Law exhausted := by
  intro law
  obtain ⟨steps, r, _, done, _⟩ := checker_malformed [] rfl
  obtain ⟨_, _, _, h, _, _⟩ := law [] steps (false, r) done
  cases h

def family : Registration arena (type_of% @stack_to_network) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@stack_to_network, exhausted, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stack_to_network) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckNetwork.stack_to_network.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckNetwork.Lift.family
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
    (fun _ input fuel => run network fuel (initial network input)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckNetwork
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Lift

namespace Malformed

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (input : List Bool) (invalid : decodeInput input = none),
    ∃ fuel tape,
      fuel ≤ Complexity.StackCompile.budget checker input.length (22 * input.length + 18) ∧
      O.readout () input fuel = some (.inr (false, encodeTape tape)) ∧
      tape.output = encodeResult .malformed ∧ tape.size ≤ input.length + 2 * fuel

private theorem replacement_fails : ¬ arena.Law exhausted := by
  intro law
  obtain ⟨_, _, _, h, _, _⟩ := law [] rfl
  cases h

def family : Registration arena (type_of% @network_malformed) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@network_malformed, exhausted, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@network_malformed) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckNetwork.network_malformed.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckNetwork.Malformed.family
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
    (fun _ input fuel => run network fuel (initial network input)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckNetwork
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Malformed

namespace Total

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ input : List Bool,
    let result : _root_.D5.S0.Rewriting.TypedSKCodec.Result := checkInput input
    let decision : Bool := match result with
      | .accepted _ => true
      | .malformed => false
      | .rejected => false
    ∃ steps fuel tape registers,
      Complexity.StackMachine.runInput checker steps input = some (decision, registers) ∧
      fuel ≤ Complexity.StackCompile.budget checker input.length (stackBudget input.length) ∧
      O.readout () input fuel = some (.inr (decision, encodeTape tape)) ∧
      tape.output = encodeResult result ∧ tape.size ≤ input.length + 2 * fuel

private theorem replacement_fails : ¬ arena.Law exhausted := by
  intro law
  obtain ⟨_, _, _, _, _, _, h, _, _⟩ := law []
  cases h

def family : Registration arena (type_of% @checker_network_total) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@checker_network_total, exhausted, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@checker_network_total) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckNetwork.checker_network_total.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckNetwork.Total.family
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
    (fun _ input fuel => run network fuel (initial network input)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckNetwork
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Total

namespace Observed

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (input : List Bool) (fuel : Nat) (b : Bool) (t : Complexity.Tape)
    (done : O.readout () input fuel = some (.inr (b, encodeTape t))),
    b = (match checkInput input with
      | .accepted _ => true
      | .malformed => false
      | .rejected => false) ∧
    t.output = encodeResult (checkInput input)

private theorem replacement_fails : ¬ arena.Law forged := by
  intro law
  have impossible := (law [] 0 true (Complexity.Tape.ofInput []) rfl).1
  have unequal : true ≠ false := by decide
  exact unequal impossible

def family : Registration arena (type_of% @checker_network_observation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@checker_network_observation, forged, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual forged replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@checker_network_observation) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckNetwork.checker_network_observation.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckNetwork.Observed.family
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
    (fun _ input fuel => run network fuel (initial network input)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckNetwork
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Observed

namespace Entry

private abbrev entrySignature : Signature :=
  signature Unit (fun _ => Program 4008) (fun _ => Fin 4008)

private def read : Realization entrySignature :=
  realize entrySignature (fun _ _ program => program.start) (fun e => nomatch e)

private def replacement : Realization entrySignature :=
  realize entrySignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev entryArena : Arena where
  signature := entrySignature
  Law O := O.readout () () network = 0

private theorem replacement_fails : ¬ entryArena.Law replacement := by
  exact (by decide : (1 : Fin 4008) ≠ 0)

private theorem varies : ObservationalDependence entrySignature read := by
  intro role
  cases role
  refine ⟨(), network, { network with start := 1 }, ?_⟩
  intro h
  change network.start = 1 at h
  rw [compact_start] at h
  exact (by decide : (0 : Fin 4008) ≠ 1) h

def family : Registration entryArena (type_of% @compact_start) where
  actual := read
  bridge := Iff.rfl
  variation := ⟨@compact_start, replacement, replacement_fails⟩
  sensitivity := sensitivity entryArena.Law read replacement replacement_fails
  dependence := varies

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@compact_start) (Realization entrySignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckNetwork.compact_start.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckNetwork.Entry.family
  realizationSource := none
  generated := false
  arena := .source ⟨entryArena⟩
  objectArena := .source ⟨entryArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source entryArena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize entrySignature
    (fun _ _ program => program.start) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckNetwork
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Entry

end
end Reg.D5.S0.Rewriting.TypedSKCheckNetwork
