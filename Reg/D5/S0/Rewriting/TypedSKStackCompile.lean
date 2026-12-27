import D5.S0.Rewriting.TypedSKStackCompile
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.Support.BinaryMachineAudit

/-! Source-bound readouts of the actual compiler, finite stack operations and
their exact running-time bounds. -/

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKStackCompile

open _root_.Complexity
open _root_.D5.S0.Computability
open _root_.D5.S0.Rewriting.TypedSK (Ty)
open _root_.D5.S0.Rewriting.TypedSKCodec (encodeResult putTokens tyTokens)
open _root_.D5.S0.Rewriting.TypedSKStackCompile
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.Reg.Support.BinaryMachineAudit (no_zero_exec)
open LeanInformationAudit

noncomputable section

private def tiny (k : Nat) : StackMachine.Machine where
  «stacks» := k
  states := 0
  start := 0
  code := fun _ => .halt true

private abbrev compileSignature : Signature :=
  signature Unit (fun _ => StackMachine.Machine) (fun _ => Machine)

private def compileActual : Realization compileSignature :=
  realize compileSignature (fun _ _ m => StackCompile.compile m) (fun e => nomatch e)

private def compileErased : Realization compileSignature :=
  realize compileSignature (fun _ _ _ => StackCompile.compile (tiny 0)) (fun e => nomatch e)

private theorem compileDepends : ObservationalDependence compileSignature compileActual := by
  intro role
  cases role
  refine ⟨(), tiny 0, tiny 1, ?_⟩
  intro same
  have sizes := congrArg (fun m : Machine => m.states + 1) same
  change (StackCompile.compile (tiny 0)).states + 1 =
    (StackCompile.compile (tiny 1)).states + 1 at sizes
  rw [targetStateCount (tiny 0), targetStateCount (tiny 1)] at sizes
  change 51 = 55 at sizes
  cases sizes

private abbrev costSignature : Signature :=
  signature Unit (fun _ => Nat) (fun _ => Nat)

private def costActual (offset : Nat) : Realization costSignature :=
  realize costSignature (fun _ _ n => n + offset) (fun e => nomatch e)

private def costErased : Realization costSignature :=
  realize costSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem costDepends (offset first second : Nat) (different : first ≠ second) :
    ObservationalDependence costSignature (costActual offset) := by
  intro role
  cases role
  refine ⟨(), first, second, ?_⟩
  intro same
  change first + offset = second + offset at same
  exact different (Nat.add_right_cancel same)

private theorem noExecAtZeroBound {k : Nat} {L : Type} {program : StackProgram.Program k L}
    {q r count result} (bound : count ≤ 0) (ran : StackProgram.Exec program q r count result) :
    False := by
  have zero : count = 0 := Nat.eq_zero_of_le_zero bound
  subst count
  exact no_zero_exec ran

namespace TargetStateCount

private abbrev arena : Arena where
  signature := compileSignature
  Law O := ∀ (program : StackMachine.Machine),
      (O.readout () () program).states + 1 =
        (program.states + 1) * (3 * program.stacks + 38) + program.stacks + 13

private theorem replacement_fails : ¬ arena.Law compileErased := by
  intro law
  have bad := law (tiny 1)
  change (StackCompile.compile (tiny 0)).states + 1 = 55 at bad
  rw [targetStateCount (tiny 0)] at bad
  change 51 = 55 at bad
  cases bad

def family : Registration arena (type_of% @targetStateCount) where
  actual := compileActual
  bridge := Iff.rfl
  variation := ⟨@targetStateCount, compileErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law compileActual compileErased replacement_fails
  dependence := compileDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@targetStateCount) (Realization compileSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.targetStateCount.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.TargetStateCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize compileSignature
    (fun _ _ m => StackCompile.compile m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TargetStateCount

namespace FitsStateWord

private abbrev arena : Arena where
  signature := compileSignature
  Law O := ∀ (program : StackMachine.Machine),
      (O.readout () () program).states + 1 ≤ 4096 ↔
        (program.states + 1) * (3 * program.stacks + 38) + program.stacks + 13 ≤ 4096

private theorem replacement_fails : ¬ arena.Law compileErased := by
  intro law
  have small : (StackCompile.compile (tiny 0)).states + 1 ≤ 4096 := by
    rw [targetStateCount]
    decide +kernel
  have bad := (law (tiny 1024)).mp small
  change 4147 ≤ 4096 at bad
  omega

def family : Registration arena (type_of% @fitsStateWord) where
  actual := compileActual
  bridge := Iff.rfl
  variation := ⟨@fitsStateWord, compileErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law compileActual compileErased replacement_fails
  dependence := compileDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fitsStateWord) (Realization compileSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.fitsStateWord.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.FitsStateWord.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize compileSignature
    (fun _ _ m => StackCompile.compile m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FitsStateWord

namespace FramingStateCount

private abbrev arena : Arena where
  signature := compileSignature
  Law O :=
      (O.readout () () syntaxFrameMachine).states + 1 = 1531

private theorem replacement_fails : ¬ arena.Law compileErased := by
  intro law
  change (StackCompile.compile (tiny 0)).states + 1 = 1531 at law
  rw [targetStateCount (tiny 0)] at law
  change 51 = 1531 at law
  cases law

def family : Registration arena (type_of% @syntaxFrameMachine_state_count) where
  actual := compileActual
  bridge := Iff.rfl
  variation := ⟨@syntaxFrameMachine_state_count, compileErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law compileActual compileErased replacement_fails
  dependence := compileDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@syntaxFrameMachine_state_count) (Realization compileSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.syntaxFrameMachine_state_count.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.FramingStateCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize compileSignature
    (fun _ _ m => StackCompile.compile m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FramingStateCount

namespace WordTransfer

private abbrev readoutSignature : Signature :=
  signature (Σ _ : StackMachine.Machine, List Bool) (fun _ => Nat) (fun _ => Nat)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackCompile.budget p.1 p.2.length fuel)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨tiny 0, []⟩, 0, 1, ?_⟩
  change StackCompile.budget (tiny 0) 0 0 ≠ StackCompile.budget (tiny 0) 0 1
  decide +kernel

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (program : StackMachine.Machine) (fuel : Nat) (input : List Bool)
      (fits : (StackCompile.compile program).states + 1 ≤ 4096)
      (out : Bool × StackMachine.Registers program.stacks)
      (h : StackMachine.runInput program fuel input = some out),
      ∃ time tape, time ≤ O.readout () ⟨program, input⟩ fuel ∧
        WordNetwork.run (WordNetwork.compile (StackCompile.compile program) fits) time
          (WordNetwork.initial (WordNetwork.compile (StackCompile.compile program) fits) input) =
            some (.inr (out.1, WordNetwork.encodeTape tape)) ∧
        tape.output = out.2 0 ∧
        (WordNetwork.encodeTape tape).size ≤ input.length + 2 * time

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  let r : StackMachine.Registers (tiny 0).stacks := fun _ => []
  have fits : (StackCompile.compile (tiny 0)).states + 1 ≤ 4096 := by
    rw [targetStateCount]
    decide +kernel
  have source : StackMachine.runInput (tiny 0) 1 [] = some (true, r) := rfl
  obtain ⟨time, tape, bound, halted, _, _⟩ := law (tiny 0) 1 [] fits (true, r) source
  change time ≤ 0 at bound
  have zero : time = 0 := Nat.eq_zero_of_le_zero bound
  subst time
  change (none : Option (WordNetwork.Fault ⊕ (Bool × WordNetwork.Tape))) = some _ at halted
  cases halted

def family : Registration arena (type_of% @run_word_network) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@run_word_network, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_word_network) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.run_word_network.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.WordTransfer.family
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
    (fun _ p fuel => StackCompile.budget p.1 p.2.length fuel) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WordTransfer

namespace FramingWordHalt

private abbrev readoutSignature : Signature :=
  signature (List Bool) (fun _ => Nat) (fun _ => Nat)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ input fuel => StackCompile.budget syntaxFrameMachine input.length fuel)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨[], 0, 1, ?_⟩
  change StackCompile.budget syntaxFrameMachine 0 0 ≠ StackCompile.budget syntaxFrameMachine 0 1
  decide +kernel

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (input : List Bool),
      let m := StackCompile.compile syntaxFrameMachine
      let fits : m.states + 1 ≤ 4096 := by rw [syntaxFrameMachine_state_count]; decide
      let program := WordNetwork.compile m fits
      ∃ time tape b, time ≤ O.readout () input (16 * input.length + 8) ∧
        WordNetwork.run program time (WordNetwork.initial program input) =
          some (.inr (b, WordNetwork.encodeTape tape)) ∧
        (WordNetwork.encodeTape tape).size ≤ input.length + 2 * time

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨time, tape, decision, bound, halted, _⟩ := law []
  change time ≤ 0 at bound
  have zero : time = 0 := Nat.eq_zero_of_le_zero bound
  subst time
  change (none : Option (WordNetwork.Fault ⊕ (Bool × WordNetwork.Tape))) = some _ at halted
  cases halted

def family : Registration arena (type_of% @syntaxFrameMachine_word_halt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@syntaxFrameMachine_word_halt, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@syntaxFrameMachine_word_halt) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.syntaxFrameMachine_word_halt.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.FramingWordHalt.family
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
    (fun _ input fuel => StackCompile.budget syntaxFrameMachine input.length fuel) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FramingWordHalt

namespace FramingTotal

private abbrev readoutSignature : Signature :=
  signature (List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 1))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ input fuel => StackMachine.runInput syntaxFrameMachine fuel input)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨[], 0, 8, ?_⟩
  intro same
  obtain ⟨result, done⟩ := syntaxFrameMachine_total []
  change (none : Option (Bool × StackMachine.Registers 1)) = _ at same
  have bad := same.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (input : List Bool),
      ∃ out, O.readout () input (16 * input.length + 8) = some out

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨result, bad⟩ := law []
  change (none : Option (Bool × StackMachine.Registers 1)) = some _ at bad
  cases bad

def family : Registration arena (type_of% @syntaxFrameMachine_total) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@syntaxFrameMachine_total, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@syntaxFrameMachine_total) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.syntaxFrameMachine_total.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.FramingTotal.family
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
    (fun _ input fuel => StackMachine.runInput syntaxFrameMachine fuel input) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FramingTotal

namespace FrameAgreement

private abbrev readoutSignature : Signature :=
  signature (Σ _ : List Bool, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 1))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackMachine.run frameComparison fuel
      ⟨0, pairRegisters (frameBits p.1 ++ p.2.1) (frameBits p.1 ++ p.2.2)⟩)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨[], [], []⟩, 0, 3, ?_⟩
  intro same
  have done := frameComparison_agree [] [] []
  change (none : Option (Bool × StackMachine.Registers 1)) = _ at same
  have bad := same.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (payload left right : List Bool),
      O.readout () ⟨payload, left, right⟩ (4 * payload.length + 3) =
        some (true, pairRegisters left right)

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law [] [] []
  change (none : Option (Bool × StackMachine.Registers 1)) = some _ at bad
  cases bad

def family : Registration arena (type_of% @frameComparison_agree) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@frameComparison_agree, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frameComparison_agree) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.frameComparison_agree.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.FrameAgreement.family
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
    (fun _ p fuel => StackMachine.run frameComparison fuel
      ⟨0, pairRegisters (frameBits p.1 ++ p.2.1) (frameBits p.1 ++ p.2.2)⟩) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FrameAgreement

namespace FrameComparisonExact

private abbrev readoutSignature : Signature :=
  signature (Σ _ : List Bool, Σ _ : List Bool, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 1))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackMachine.run frameComparison fuel
      ⟨0, pairRegisters (frameBits p.1 ++ p.2.2.1) (frameBits p.2.1 ++ p.2.2.2)⟩)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨[], [], [], []⟩, 0, 3, ?_⟩
  intro same
  have done := frameComparison_exact [] [] [] []
  have observed := congrArg (Option.map Prod.fst) same
  change (none : Option Bool) = _ at observed
  have bad := observed.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (first second left right : List Bool),
      (O.readout () ⟨first, second, left, right⟩ (4 * first.length + 3)).map Prod.fst =
        some (decide (first = second))

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law [] [] [] []
  change (none : Option Bool) = some _ at bad
  cases bad

def family : Registration arena (type_of% @frameComparison_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@frameComparison_exact, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frameComparison_exact) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.frameComparison_exact.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.FrameComparisonExact.family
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
    (fun _ p fuel => StackMachine.run frameComparison fuel
      ⟨0, pairRegisters (frameBits p.1 ++ p.2.2.1) (frameBits p.2.1 ++ p.2.2.2)⟩) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FrameComparisonExact

namespace FrameTypeEquality

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Ty, Σ _ : Ty, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 1))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackMachine.run frameComparison fuel
      ⟨0, pairRegisters (frameBits (typePrefix p.1) ++ p.2.2.1)
        (frameBits (typePrefix p.2.1) ++ p.2.2.2)⟩)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨.atom 0, .atom 0, [], []⟩, 0, (4 * (typePrefix (.atom 0)).length + 3), ?_⟩
  intro same
  have done := frameComparison_type_eq (.atom 0) (.atom 0) [] []
  have observed := congrArg (Option.map Prod.fst) same
  change (none : Option Bool) = _ at observed
  have bad := observed.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (a b : Ty) (left right : List Bool),
      (O.readout () ⟨a, b, left, right⟩ (4 * (typePrefix a).length + 3)).map Prod.fst =
        some (decide (a = b))

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law (.atom 0) (.atom 0) [] []
  change (none : Option Bool) = some _ at bad
  cases bad

def family : Registration arena (type_of% @frameComparison_type_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@frameComparison_type_eq, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frameComparison_type_eq) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.frameComparison_type_eq.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.FrameTypeEquality.family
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
    (fun _ p fuel => StackMachine.run frameComparison fuel
      ⟨0, pairRegisters (frameBits (typePrefix p.1) ++ p.2.2.1)
        (frameBits (typePrefix p.2.1) ++ p.2.2.2)⟩) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FrameTypeEquality

namespace TypeSegment

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Ty, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 2))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run typeSegmentProgram fuel typeSegmentProgram.start
      (segmentSlots (typePrefix p.1 ++ p.2.1) p.2.2 []))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨.atom 0, [], []⟩, 0, ((2 + prefixCost (.atom 0)) + 1), ?_⟩
  intro same
  have done := typeSegment_run (.atom 0) [] []
  change (none : Option (Bool × StackMachine.Registers 2)) = _ at same
  have bad := same.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (ty : Ty) (rest saved : List Bool),
      O.readout () ⟨ty, rest, saved⟩ ((2 + prefixCost ty) + 1) =
        some (true, segmentSlots rest ((typePrefix ty).reverse ++ saved) [])

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law (.atom 0) [] []
  change (none : Option (Bool × StackMachine.Registers 2)) = some _ at bad
  cases bad

def family : Registration arena (type_of% @typeSegment_run) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@typeSegment_run, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeSegment_run) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeSegment_run.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.TypeSegment.family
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
    (fun _ p fuel => StackProgram.run typeSegmentProgram fuel typeSegmentProgram.start
      (segmentSlots (typePrefix p.1 ++ p.2.1) p.2.2 [])) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TypeSegment

namespace DelimitedTypeSegment

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Ty, Σ _ : List Bool, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 2))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run delimitedTypeSegment fuel delimitedTypeSegment.start
      (segmentSlots (typePrefix p.1 ++ p.2.1) p.2.2.1 (false :: p.2.2.2)))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨.atom 0, [], [], []⟩, 0, (2 + prefixCost (.atom 0) + 1), ?_⟩
  intro same
  have done := delimitedTypeSegment_run (.atom 0) [] [] []
  change (none : Option (Bool × StackMachine.Registers 2)) = _ at same
  have bad := same.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (ty : Ty) (rest saved pending : List Bool),
      O.readout () ⟨ty, rest, saved, pending⟩ (2 + prefixCost ty + 1) =
        some (true, segmentSlots rest ((typePrefix ty).reverse ++ saved) pending)

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law (.atom 0) [] [] []
  change (none : Option (Bool × StackMachine.Registers 2)) = some _ at bad
  cases bad

def family : Registration arena (type_of% @delimitedTypeSegment_run) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@delimitedTypeSegment_run, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@delimitedTypeSegment_run) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.delimitedTypeSegment_run.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.DelimitedTypeSegment.family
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
    (fun _ p fuel => StackProgram.run delimitedTypeSegment fuel delimitedTypeSegment.start
      (segmentSlots (typePrefix p.1 ++ p.2.1) p.2.2.1 (false :: p.2.2.2))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DelimitedTypeSegment

namespace FrameIndexHit

private abbrev readoutSignature : Signature :=
  signature (Σ _ : List (List Bool), Σ _ : List Bool, Σ _ : List Bool, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 3))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run frameIndexProgram fuel frameIndexProgram.start
      (indexSlots (p.1.flatMap frameBits ++ (frameBits p.2.1 ++ p.2.2.1))
        (List.replicate p.1.length true) p.2.2.2.1 p.2.2.2.2))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨[], [], [], [], []⟩, 0, (4 + skippedFrameCost []), ?_⟩
  intro same
  have done := frameIndex_hit [] [] [] [] []
  change (none : Option (Bool × StackMachine.Registers 3)) = _ at same
  have bad := same.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (earlier : List (List Bool)) (payload rest saved output : List Bool),
      O.readout () ⟨earlier, payload, rest, saved, output⟩
          (4 * payload.length + 4 + skippedFrameCost earlier) =
        some (true, indexSlots rest [] ((earlier.flatMap frameBits).reverse ++ saved)
          ((frameBits payload).reverse ++ output))

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law [] [] [] [] []
  change (none : Option (Bool × StackMachine.Registers 3)) = some _ at bad
  cases bad

def family : Registration arena (type_of% @frameIndex_hit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@frameIndex_hit, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frameIndex_hit) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.frameIndex_hit.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.FrameIndexHit.family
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
    (fun _ p fuel => StackProgram.run frameIndexProgram fuel frameIndexProgram.start
      (indexSlots (p.1.flatMap frameBits ++ (frameBits p.2.1 ++ p.2.2.1))
        (List.replicate p.1.length true) p.2.2.2.1 p.2.2.2.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FrameIndexHit

namespace FrameIndexMiss

private abbrev readoutSignature : Signature :=
  signature (Σ _ : List (List Bool), Σ _ : Nat, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 3))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run frameIndexProgram fuel frameIndexProgram.start
      (indexSlots (p.1.flatMap frameBits) (List.replicate (p.1.length + p.2.1) true)
        p.2.2.1 p.2.2.2))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨[], 0, [], []⟩, 0, (3 + skippedFrameCost []), ?_⟩
  intro same
  obtain ⟨result, done⟩ := frameIndex_miss [] 0 [] []
  change (none : Option (Bool × StackMachine.Registers 3)) = _ at same
  have bad := same.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (frames : List (List Bool)) (extra : Nat) (saved output : List Bool),
      ∃ registers,
        O.readout () ⟨frames, extra, saved, output⟩ (3 + skippedFrameCost frames) =
          some (false, registers)

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨result, bad⟩ := law [] 0 [] []
  change (none : Option (Bool × StackMachine.Registers 3)) = some _ at bad
  cases bad

def family : Registration arena (type_of% @frameIndex_miss) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@frameIndex_miss, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frameIndex_miss) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.frameIndex_miss.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.FrameIndexMiss.family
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
    (fun _ p fuel => StackProgram.run frameIndexProgram fuel frameIndexProgram.start
      (indexSlots (p.1.flatMap frameBits) (List.replicate (p.1.length + p.2.1) true)
        p.2.2.1 p.2.2.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FrameIndexMiss

namespace TypeApplicationArrow

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Ty, Σ _ : Ty, Σ _ : Ty, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 2))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run typeApplicationProgram fuel typeApplicationProgram.start
      (segmentSlots (typePrefix (.arr p.1 p.2.1) ++ p.2.2.2.1)
        (typePrefix p.2.2.1 ++ p.2.2.2.2) []))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨.atom 0, .atom 0, .atom 0, [], []⟩, 0, (prefixCost (.atom 0) + 4), ?_⟩
  intro same
  have done := (typeApplication_arrow (.atom 0) (.atom 0) (.atom 0) [] []).1
  have observed := congrArg (Option.map Prod.fst) same
  change (none : Option Bool) = _ at observed
  have bad := observed.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (domain codomain argument : Ty) (xs ys : List Bool),
      let fuel := prefixCost domain + 4
      let result := O.readout () ⟨domain, codomain, argument, xs, ys⟩ fuel
      result.map Prod.fst = some (decide (domain = argument)) ∧
        (domain = argument →
          result = some (true, segmentSlots (typePrefix codomain ++ xs) ys []))

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := (law (.atom 0) (.atom 0) (.atom 0) [] []).1
  change (none : Option Bool) = some _ at bad
  cases bad

def family : Registration arena (type_of% @typeApplication_arrow) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@typeApplication_arrow, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeApplication_arrow) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeApplication_arrow.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.TypeApplicationArrow.family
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
    (fun _ p fuel => StackProgram.run typeApplicationProgram fuel typeApplicationProgram.start
      (segmentSlots (typePrefix (.arr p.1 p.2.1) ++ p.2.2.2.1)
        (typePrefix p.2.2.1 ++ p.2.2.2.2) [])) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TypeApplicationArrow

namespace TypeApplicationAtom

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Nat, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 2))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run typeApplicationProgram fuel typeApplicationProgram.start
      (segmentSlots (typePrefix (.atom p.1) ++ p.2.1) p.2.2 []))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨0, [], []⟩, 0, 2, ?_⟩
  intro same
  have done := typeApplication_atom 0 [] []
  have observed := congrArg (Option.map Prod.fst) same
  change (none : Option Bool) = _ at observed
  have bad := observed.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (name : Nat) (xs argument : List Bool),
      (O.readout () ⟨name, xs, argument⟩ 2).map Prod.fst = some false

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law 0 [] []
  change (none : Option Bool) = some _ at bad
  cases bad

def family : Registration arena (type_of% @typeApplication_atom) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@typeApplication_atom, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeApplication_atom) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeApplication_atom.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.TypeApplicationAtom.family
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
    (fun _ p fuel => StackProgram.run typeApplicationProgram fuel typeApplicationProgram.start
      (segmentSlots (typePrefix (.atom p.1) ++ p.2.1) p.2.2 [])) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TypeApplicationAtom

namespace UnaryAtom

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Nat, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 1))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run (readUnaryPayload true) fuel 0
      (pairRegisters (List.replicate p.1 true ++ false :: p.2.1) p.2.2))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨0, [], []⟩, 0, 4, ?_⟩
  intro same
  have done := readUnary_atom 0 [] []
  change (none : Option (Bool × StackMachine.Registers 1)) = _ at same
  have bad := same.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (name : Nat) (rest stack : List Bool),
      O.readout () ⟨name, rest, stack⟩ (2 * name + 4) =
        some (true, pairRegisters rest (typePrefix (.atom name) ++ stack))

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law 0 [] []
  change (none : Option (Bool × StackMachine.Registers 1)) = some _ at bad
  cases bad

def family : Registration arena (type_of% @readUnary_atom) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@readUnary_atom, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@readUnary_atom) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.readUnary_atom.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.UnaryAtom.family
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
    (fun _ p fuel => StackProgram.run (readUnaryPayload true) fuel 0
      (pairRegisters (List.replicate p.1 true ++ false :: p.2.1) p.2.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UnaryAtom

namespace UnaryVariable

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Nat, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 1))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run (readUnaryPayload false) fuel 0
      (pairRegisters (List.replicate p.1 true ++ false :: p.2.1) p.2.2))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨0, [], []⟩, 0, 3, ?_⟩
  intro same
  have done := readUnary_variable 0 [] []
  change (none : Option (Bool × StackMachine.Registers 1)) = _ at same
  have bad := same.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (index : Nat) (rest stack : List Bool),
      O.readout () ⟨index, rest, stack⟩ (2 * index + 3) =
        some (true, pairRegisters rest (List.replicate index true ++ false :: stack))

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law 0 [] []
  change (none : Option (Bool × StackMachine.Registers 1)) = some _ at bad
  cases bad

def family : Registration arena (type_of% @readUnary_variable) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@readUnary_variable, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@readUnary_variable) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.readUnary_variable.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.UnaryVariable.family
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
    (fun _ p fuel => StackProgram.run (readUnaryPayload false) fuel 0
      (pairRegisters (List.replicate p.1 true ++ false :: p.2.1) p.2.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UnaryVariable

namespace ArrowExecution

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (a b : Ty) (stack : List Bool),
      ∃ steps, steps ≤ O.readout () ()
        (prefixCost a + prefixCost b + 2 * ((typePrefix a).length + (typePrefix b).length)) ∧
        StackProgram.Exec typeArrowProgram typeArrowProgram.start
          (arrowSlots (typePrefix b ++ (typePrefix a ++ stack)) [] [] []) steps
          (true, arrowSlots (typePrefix (.arr a b) ++ stack) [] [] [])

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  obtain ⟨steps, bound, run⟩ := law (.atom 0) (.atom 0) []
  exact noExecAtZeroBound bound run

def family : Registration arena (type_of% @typeArrow_exec) where
  actual := costActual 12
  bridge := Iff.rfl
  variation := ⟨@typeArrow_exec, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 12) costErased replacement_fails
  dependence := costDepends 12
    (prefixCost (.atom 0) + prefixCost (.atom 0) +
      2 * ((typePrefix (.atom 0)).length + (typePrefix (.atom 0)).length))
    (prefixCost (.atom 1) + prefixCost (.atom 0) +
      2 * ((typePrefix (.atom 1)).length + (typePrefix (.atom 0)).length))
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeArrow_exec) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeArrow_exec.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.ArrowExecution.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 12) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ArrowExecution

namespace KExecution

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (a b : Ty) (stack : List Bool),
      StackProgram.Exec typeKProgram typeKProgram.start
        (arrowSlots stack (typePrefix a) (typePrefix b) [])
        (O.readout () () (10 * (typePrefix a).length + 5 * (typePrefix b).length))
        (true, arrowSlots (typePrefix (.arr a (.arr b a)) ++ stack) (typePrefix a) (typePrefix b) [])

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  have bad := law (.atom 0) (.atom 0) []
  exact no_zero_exec bad

def family : Registration arena (type_of% @typeK_exec) where
  actual := costActual 16
  bridge := Iff.rfl
  variation := ⟨@typeK_exec, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 16) costErased replacement_fails
  dependence := costDepends 16
    (10 * (typePrefix (.atom 0)).length + 5 * (typePrefix (.atom 0)).length)
    (10 * (typePrefix (.atom 1)).length + 5 * (typePrefix (.atom 0)).length)
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeK_exec) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeK_exec.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.KExecution.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 16) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KExecution

namespace SExecution

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (a b c : Ty) (stack : List Bool),
      StackProgram.Exec typeSProgram typeSProgram.start
        (sSlots stack (typePrefix a) (typePrefix b) (typePrefix c))
        (O.readout () ()
          (15 * (typePrefix a).length + 10 * ((typePrefix b).length + (typePrefix c).length)))
        (true, sSlots (typePrefix (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))) ++ stack)
          (typePrefix a) (typePrefix b) (typePrefix c))

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  have bad := law (.atom 0) (.atom 0) (.atom 0) []
  exact no_zero_exec bad

def family : Registration arena (type_of% @typeS_exec) where
  actual := costActual 40
  bridge := Iff.rfl
  variation := ⟨@typeS_exec, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 40) costErased replacement_fails
  dependence := costDepends 40
    (15 * (typePrefix (.atom 0)).length +
      10 * ((typePrefix (.atom 0)).length + (typePrefix (.atom 0)).length))
    (15 * (typePrefix (.atom 1)).length +
      10 * ((typePrefix (.atom 0)).length + (typePrefix (.atom 0)).length))
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeS_exec) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeS_exec.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.SExecution.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 40) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SExecution

namespace StackApplyArrow

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (argument domain codomain : Ty) (stack : List Bool),
      ∃ steps out, steps ≤ O.readout () ()
        (prefixCost argument + prefixCost domain + 2 * (typePrefix argument).length) ∧
        StackProgram.Exec typeStackApply typeStackApply.start
          (arrowSlots (typePrefix argument ++ (typePrefix (.arr domain codomain) ++ stack)) [] [] [])
          steps (decide (domain = argument), out) ∧
        (domain = argument → out = arrowSlots (typePrefix codomain ++ stack) [] [] [])

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  obtain ⟨steps, result, bound, run, _⟩ := law (.atom 0) (.atom 0) (.atom 0) []
  exact noExecAtZeroBound bound run

def family : Registration arena (type_of% @typeStackApply_arrow) where
  actual := costActual 9
  bridge := Iff.rfl
  variation := ⟨@typeStackApply_arrow, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 9) costErased replacement_fails
  dependence := costDepends 9
    (prefixCost (.atom 0) + prefixCost (.atom 0) + 2 * (typePrefix (.atom 0)).length)
    (prefixCost (.atom 1) + prefixCost (.atom 0) + 2 * (typePrefix (.atom 1)).length)
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeStackApply_arrow) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeStackApply_arrow.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.StackApplyArrow.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 9) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end StackApplyArrow

namespace StackApplyAtom

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (argument : Ty) (name : Nat) (stack : List Bool),
      ∃ steps out, steps ≤ O.readout () () (prefixCost argument + 2 * (typePrefix argument).length) ∧
        StackProgram.Exec typeStackApply typeStackApply.start
          (arrowSlots (typePrefix argument ++ (typePrefix (.atom name) ++ stack)) [] [] [])
          steps (false, out)

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  obtain ⟨steps, result, bound, run⟩ := law (.atom 0) 0 []
  exact noExecAtZeroBound bound run

def family : Registration arena (type_of% @typeStackApply_atom) where
  actual := costActual 7
  bridge := Iff.rfl
  variation := ⟨@typeStackApply_atom, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 7) costErased replacement_fails
  dependence := costDepends 7
    (prefixCost (.atom 0) + 2 * (typePrefix (.atom 0)).length)
    (prefixCost (.atom 1) + 2 * (typePrefix (.atom 1)).length)
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeStackApply_atom) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeStackApply_atom.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.StackApplyAtom.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 7) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end StackApplyAtom

namespace ResultExecution

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (ty : Ty),
      ∃ steps, steps ≤ O.readout () () (emitTime ty + 2 * (putTokens (tyTokens ty)).length) ∧
        StackProgram.Exec typeResultProgram typeResultProgram.start
          (segmentSlots (typePrefix ty) [] []) steps
          (true, segmentSlots (encodeResult (.accepted ty)) [] [])

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  obtain ⟨steps, bound, run⟩ := law (.atom 0)
  exact noExecAtZeroBound bound run

def family : Registration arena (type_of% @typeResult_exec) where
  actual := costActual 7
  bridge := Iff.rfl
  variation := ⟨@typeResult_exec, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 7) costErased replacement_fails
  dependence := costDepends 7
    (emitTime (.atom 0) + 2 * (putTokens (tyTokens (.atom 0))).length)
    (emitTime (.atom 1) + 2 * (putTokens (tyTokens (.atom 1))).length)
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeResult_exec) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeResult_exec.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.ResultExecution.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 7) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ResultExecution

namespace ContextBinding

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (ty : Ty) (Γ : List Ty),
      ∃ time, time ≤ O.readout () () (5 * (typePrefix ty).length) ∧
        StackProgram.Exec contextBindProgram contextBindProgram.start
          (segmentSlots (typePrefix ty) (contextBits Γ) []) time
          (true, segmentSlots [] (contextBits (ty :: Γ)) [])

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  obtain ⟨steps, bound, run⟩ := law (.atom 0) []
  exact noExecAtZeroBound bound run

def family : Registration arena (type_of% @contextBind_exec) where
  actual := costActual 5
  bridge := Iff.rfl
  variation := ⟨@contextBind_exec, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 5) costErased replacement_fails
  dependence := costDepends 5
    (5 * (typePrefix (.atom 0)).length) (5 * (typePrefix (.atom 1)).length)
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@contextBind_exec) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.contextBind_exec.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.ContextBinding.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 5) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContextBinding

namespace ContextVariableHit

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (earlier : List Ty) (ty : Ty)
      (later : List Ty) (stack : List Bool),
      let Γ := earlier ++ ty :: later
      ∃ time, time ≤ O.readout () () (5 * (contextBits earlier).length + 9 * (typePrefix ty).length) ∧
        StackProgram.Exec contextVariableProgram contextVariableProgram.start
          (indexSlots (contextBits Γ) (List.replicate earlier.length true ++ false :: stack) [] [])
          time (true, indexSlots (contextBits Γ) (typePrefix ty ++ stack) [] [])

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  obtain ⟨steps, bound, run⟩ := law [] (.atom 0) [] []
  exact noExecAtZeroBound bound run

def family : Registration arena (type_of% @contextVariable_hit) where
  actual := costActual 10
  bridge := Iff.rfl
  variation := ⟨@contextVariable_hit, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 10) costErased replacement_fails
  dependence := costDepends 10
    (5 * (contextBits []).length + 9 * (typePrefix (.atom 0)).length)
    (5 * (contextBits []).length + 9 * (typePrefix (.atom 1)).length)
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@contextVariable_hit) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.contextVariable_hit.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.ContextVariableHit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 10) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContextVariableHit

namespace ContextVariableMiss

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (Γ : List Ty) (extra : Nat) (stack : List Bool),
      ∃ time result, time ≤ O.readout () () (3 * (contextBits Γ).length) ∧
        StackProgram.Exec contextVariableProgram contextVariableProgram.start
          (indexSlots (contextBits Γ) (List.replicate (Γ.length + extra) true ++ false :: stack) [] [])
          time (false, result)

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  obtain ⟨steps, result, bound, run⟩ := law [] 0 []
  exact noExecAtZeroBound bound run

def family : Registration arena (type_of% @contextVariable_miss) where
  actual := costActual 3
  bridge := Iff.rfl
  variation := ⟨@contextVariable_miss, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 3) costErased replacement_fails
  dependence := costDepends 3
    (3 * (contextBits []).length) (3 * (contextBits [.atom 0]).length)
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@contextVariable_miss) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.contextVariable_miss.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.ContextVariableMiss.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 3) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContextVariableMiss

end
end Reg.D5.S0.Rewriting.TypedSKStackCompile
