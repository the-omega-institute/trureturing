import D5.S0.Rewriting.TypedSKCheckMachine
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKCheckMachine

open _root_.D5.S0.Rewriting.TypedSKCheckMachine
open _root_.D5.S0.Rewriting.TypedSKCodec (checkInput decodeInput encodeResult)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature (List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × Complexity.StackMachine.Registers checker.stacks))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ input fuel => Complexity.StackMachine.runInput checker fuel input)
    (fun e => nomatch e)

private def exhausted : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨fuel, out, _, done, _⟩ := checker_malformed [] rfl
  refine ⟨[], 0, fuel, ?_⟩
  intro same
  change none = Complexity.StackMachine.runInput checker fuel [] at same
  rw [done] at same
  cases same

namespace Malformed

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (input : List Bool) (invalid : decodeInput input = none),
    ∃ steps registers, steps ≤ 22 * input.length + 18 ∧
      O.readout () input steps = some (false, registers) ∧ registers 0 = encodeResult .malformed

private theorem replacement_fails : ¬ arena.Law exhausted := by
  intro law
  obtain ⟨_, _, _, h, _⟩ := law [] rfl
  cases h

def family : Registration arena (type_of% @checker_malformed) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@checker_malformed, exhausted, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@checker_malformed) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.checker_malformed.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.Malformed.family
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
    (fun _ input fuel => Complexity.StackMachine.runInput checker fuel input) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckMachine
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
    ∃ time registers, time ≤ stackBudget input.length ∧
      O.readout () input time = some ((match checkInput input with
        | .accepted _ => true
        | .malformed => false
        | .rejected => false), registers) ∧ registers 0 = encodeResult (checkInput input)

private theorem replacement_fails : ¬ arena.Law exhausted := by
  intro law
  obtain ⟨_, _, _, h, _⟩ := law []
  cases h

def family : Registration arena (type_of% @checker_total) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@checker_total, exhausted, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@checker_total) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.checker_total.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.Total.family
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
    (fun _ input fuel => Complexity.StackMachine.runInput checker fuel input) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckMachine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Total

namespace OrdinarySize

open _root_.D5.S0.Rewriting.TypedSKSyntaxInput (preflight)

private abbrev reportSignature : Signature :=
  signature Unit (fun _ => Complexity.StackMachine.Machine) (fun _ => Complexity.Machine)

private def read : Realization reportSignature :=
  realize reportSignature (fun _ _ input => Complexity.StackCompile.compile input) (fun e => nomatch e)

private def replacement : Realization reportSignature :=
  realize reportSignature (fun _ _ _ => Complexity.StackCompile.compile preflight) (fun e => nomatch e)

private abbrev sizeArena : Arena where
  signature := reportSignature
  Law O := checker.states + 1 = 315 ∧ (O.readout () () checker).states + 1 = 18605

private theorem replacement_fails : ¬ sizeArena.Law replacement := by
  intro h
  have smaller : (Complexity.StackCompile.compile preflight).states + 1 ≠ 18605 := by
    rw [D5.S0.Rewriting.TypedSKStackCompile.targetStateCount]
    decide +kernel
  exact smaller h.2

private theorem varies : ObservationalDependence reportSignature read := by
  intro role
  cases role
  refine ⟨(), checker, preflight, ?_⟩
  intro h
  change Complexity.StackCompile.compile checker = Complexity.StackCompile.compile preflight at h
  have sizes := congrArg (fun m : Complexity.Machine => m.states + 1) h
  rw [checker_ordinary_size.2, D5.S0.Rewriting.TypedSKStackCompile.targetStateCount] at sizes
  have different : 18605 ≠ (preflight.states + 1) * (3 * preflight.stacks + 38) +
      preflight.stacks + 13 := by decide +kernel
  exact different sizes

def family : Registration sizeArena (type_of% @checker_ordinary_size) where
  actual := read
  bridge := Iff.rfl
  variation := ⟨@checker_ordinary_size, replacement, replacement_fails⟩
  sensitivity := sensitivity sizeArena.Law read replacement replacement_fails
  dependence := varies

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@checker_ordinary_size) (Realization reportSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.checker_ordinary_size.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.OrdinarySize.family
  realizationSource := none
  generated := false
  arena := .source ⟨sizeArena⟩
  objectArena := .source ⟨sizeArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source sizeArena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reportSignature
    (fun _ _ input => Complexity.StackCompile.compile input) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckMachine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrdinarySize

end
end Reg.D5.S0.Rewriting.TypedSKCheckMachine
