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

abbrev costSignature : Signature :=
  signature Unit (fun _ => Nat) (fun _ => Nat)

def costActual (offset : Nat) : Realization costSignature :=
  realize costSignature (fun _ _ n => n + offset) (fun e => nomatch e)

def costErased : Realization costSignature :=
  realize costSignature (fun _ _ _ => 0) (fun e => nomatch e)

theorem costDepends (offset first second : Nat) (different : first ≠ second) :
    ObservationalDependence costSignature (costActual offset) := by
  intro role
  cases role
  refine ⟨(), first, second, ?_⟩
  intro same
  change first + offset = second + offset at same
  exact different (Nat.add_right_cancel same)

theorem noExecAtZeroBound {k : Nat} {L : Type} {program : StackProgram.Program k L}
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
  let r := (StackMachine.initial (tiny 0) []).registers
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
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WordTransfer

namespace FramingWordHalt

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => List Bool) (fun _ => Nat)

private def actual : Realization readoutSignature :=
  realize readoutSignature
    (fun _ _ input => StackCompile.budget syntaxFrameMachine input.length (16 * input.length + 8))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), [], [false], ?_⟩
  change (723 : Nat) ≠ 5413
  decide +kernel

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (input : List Bool),
      let m := StackCompile.compile syntaxFrameMachine
      let fits : m.states + 1 ≤ 4096 := by rw [syntaxFrameMachine_state_count]; decide
      let program := WordNetwork.compile m fits
      ∃ time tape b, time ≤ O.readout () () input ∧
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
    (fun _ _ input => StackCompile.budget syntaxFrameMachine input.length (16 * input.length + 8))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FramingWordHalt

namespace FramingTotal

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => List Bool)
    (fun _ => Option (Bool × StackMachine.Registers 1))

private def actual : Realization readoutSignature :=
  realize readoutSignature
    (fun _ _ input => StackMachine.runInput syntaxFrameMachine (16 * input.length + 8) input)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  let accepted : List Bool := [true, true, false, false, true, false, false]
  refine ⟨(), [], accepted, ?_⟩
  intro same
  change StackMachine.runInput syntaxFrameMachine 8 [] =
    StackMachine.runInput syntaxFrameMachine 120 accepted at same
  have distinct : (StackMachine.runInput syntaxFrameMachine 8 []).map Prod.fst ≠
      (StackMachine.runInput syntaxFrameMachine 120 accepted).map Prod.fst := by
    dsimp only [accepted]
    decide +kernel
  exact distinct (congrArg (Option.map Prod.fst) same)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (input : List Bool),
      ∃ out, O.readout () () input = some out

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
    (fun _ _ input => StackMachine.runInput syntaxFrameMachine (16 * input.length + 8) input)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FramingTotal

end
end Reg.D5.S0.Rewriting.TypedSKStackCompile

namespace Reg.D5.S0.Rewriting.TypedSKCheckMachine

open _root_.Complexity
open _root_.D5.S0.Rewriting.TypedSKCheckMachine (asProgram asProgram_run op_eq_of_compiled_eq)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

namespace CompiledOperation

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Nat, Nat)
    (fun p => StackProgram.Op p.1 (Fin (p.2 + 1)))
    (fun p => StackMachine.Instruction p.1 p.2)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p op => StackProgram.compileOp (.fin p.2) op) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => .halt false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {k n : Nat} {left right : StackProgram.Op k (Fin (n + 1))}
    (h : O.readout () ⟨k, n⟩ left = StackProgram.compileOp (.fin n) right),
  left = right

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law (k := 0) (n := 0) (left := .halt true) (right := .halt false) rfl
  cases bad

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨0, 0⟩, .halt false, .halt true, ?_⟩
  intro same
  change StackMachine.Instruction.halt false = StackMachine.Instruction.halt true at same
  cases same

def family : Registration arena (type_of% @op_eq_of_compiled_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@op_eq_of_compiled_eq, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@op_eq_of_compiled_eq) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.op_eq_of_compiled_eq.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.CompiledOperation.family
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
    (fun _ p op => StackProgram.compileOp (.fin p.2) op) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CompiledOperation

namespace ProgramRun

private abbrev readoutSignature : Signature :=
  signature (Σ m : StackMachine.Machine, Σ _ : Fin (m.states + 1), StackMachine.Registers m.stacks)
    (fun _ => Nat) (fun p => Option (Bool × StackMachine.Registers p.1.stacks))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run (asProgram p.1) fuel p.2.1 p.2.2) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (m : StackMachine.Machine) (fuel : Nat)
    (q : Fin (m.states + 1)) (r : StackMachine.Registers m.stacks),
  O.readout () ⟨m, q, r⟩ fuel = StackMachine.run m fuel ⟨q, r⟩

private def haltMachine : StackMachine.Machine :=
  ⟨0, 0, 0, fun _ => .halt true⟩

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law haltMachine 1 0 (fun _ => [])
  change (none : Option (Bool × StackMachine.Registers 0)) = some (true, fun _ => []) at bad
  cases bad

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨haltMachine, 0, fun _ => []⟩, 0, 1, ?_⟩
  intro same
  change (none : Option (Bool × StackMachine.Registers 0)) = some (true, fun _ => []) at same
  cases same

def family : Registration arena (type_of% @asProgram_run) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@asProgram_run, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@asProgram_run) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.asProgram_run.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.ProgramRun.family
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
    (fun _ p fuel => StackProgram.run (asProgram p.1) fuel p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackCompile
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProgramRun

end
end Reg.D5.S0.Rewriting.TypedSKCheckMachine
