/- GID: D5/S0/Rewriting/TypedSKStackCompile
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKStackCompile
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The existing stack compiler's concrete state budget for a word-network checker. -/

import D5.S0.Rewriting.TypedSKStackFrames
import D5.S0.Rewriting.TypedSKStackStorage
import D5.S0.Rewriting.TypedSKStackTypeOperations
import D5.S0.Computability.BinaryMachine.StackCompile
import D5.S0.Computability.BinaryMachine.StackFrame
import D5.S0.Computability.BinaryMachine.StackWords
import D5.S0.Computability.WordNetwork.Simulation
import D5.S0.Rewriting.TypedSK
import D5.S0.Rewriting.TypedSKCodec
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKStackCompile

open Complexity D5.S0.Computability

/-- Count all encoded control states, including the extra state of every
product encoding and the initialization part of the actual compiler. -/
theorem targetStateCount (program : StackMachine.Machine) :
    (StackCompile.compile program).states + 1 =
      (program.states + 1) * (3 * program.stacks + 38) + program.stacks + 13 := by
  simp only [StackCompile.compile, StackCompiler.sequenceMachine,
    StackInit.initMachine, StackInit.prepare, StackCompiler.rewindMachine,
    StackSimulation.compiledController, StackSimulation.compile, StackSimulation.controlEncoding,
    StackSimulation.controlSumEncoding, StackProgram.Encoding.fin, StackProgram.Encoding.sum,
    StackProgram.Encoding.prod, StackProgram.Encoding.bool]
  ring

/-- A state-table budget measured before compiling the stack controller
provides the precise capacity test needed by the 4096-word state interface. -/
theorem fitsStateWord (program : StackMachine.Machine) :
    (StackCompile.compile program).states + 1 ≤ 4096 ↔
      (program.states + 1) * (3 * program.stacks + 38) + program.stacks + 13 ≤ 4096 := by
  rw [targetStateCount]

/-- A successful finite stack run, within the state-word budget, gives an
actual word-network halt with the same decision and output register. Each
target tick allocates at most two additional explicit tape words. -/
theorem run_word_network (program : StackMachine.Machine) (fuel : Nat) (input : List Bool)
    (fits : (StackCompile.compile program).states + 1 ≤ 4096)
    (out : Bool × StackMachine.Registers program.stacks)
    (h : StackMachine.runInput program fuel input = some out) :
    ∃ time tape, time ≤ StackCompile.budget program input.length fuel ∧
      WordNetwork.run (WordNetwork.compile (StackCompile.compile program) fits) time
        (WordNetwork.initial (WordNetwork.compile (StackCompile.compile program) fits) input) =
          some (.inr (out.1, WordNetwork.encodeTape tape)) ∧
      tape.output = out.2 0 ∧
      (WordNetwork.encodeTape tape).size ≤ input.length + 2 * time := by
  let m := StackCompile.compile program
  obtain ⟨time, tape, le, runTape, output⟩ := StackCompile.simulate program fuel input out h
  have runInitial : run m time (initial m input) = some (out.1, tape) := runTape
  have size := Complexity.run_size_le m time (initial m input) (out.1, tape) runInitial
  refine ⟨time, tape, le, ?_, output, ?_⟩
  · have entry : WordNetwork.initial (WordNetwork.compile m fits) input =
        WordNetwork.encodeConfig m fits (initial m input) :=
      WordNetwork.initial_encode m fits input
    change WordNetwork.run (WordNetwork.compile m fits) time
      (WordNetwork.initial (WordNetwork.compile m fits) input) =
        some (.inr (out.1, WordNetwork.encodeTape tape))
    rw [entry, WordNetwork.run_encode, runInitial]
    rfl
  · simp only [initial, Tape.size_ofInput] at size
    simpa only [WordNetwork.encodeTape, WordNetwork.Tape.size, Tape.size, List.length_map] using size

/-- The framing pass uses register 0 for incoming bits and register 1 for
pending frames. Their codes are 00 for a type, 01 for a term and 1 for a
context. This pass only checks that the stream has a full context and term. -/
def syntaxFrameMachine : StackMachine.Machine where
  «stacks» := 1
  states := 36
  start := 0
  code q :=
    let listing : Vector (StackMachine.Instruction 1 36) 37 := #v[
      -- Read a three-bit header. Only label 0 may see input exhaustion.
      .pop 0 27 1 2, .pop 0 28 3 4, .pop 0 28 5 6,
      .pop 0 28 7 13, .pop 0 28 8 17, .pop 0 28 15 19, .pop 0 28 12 22,
      -- Atom and variable payloads are unary with a terminating zero.
      .pop 0 28 9 7, .pop 0 28 10 8,
      -- Write a type, term or context frame.
      .push 1 false 11, .push 1 true 11, .push 1 false 0, .push 1 true 0,
      -- Arrow, S and K.
      .pop 1 28 14 28, .pop 1 28 24 28,
      .pop 1 28 16 28, .pop 1 28 17 28, .pop 1 28 18 28, .pop 1 28 34 28,
      -- Application: pop two term frames and push one term frame.
      .pop 1 28 20 28, .pop 1 28 28 21, .pop 1 28 23 28,
      -- Context extension: pop a type and a context, then push a context.
      .pop 1 28 26 28,
      .pop 1 28 28 10, .pop 1 28 36 28, .pop 1 28 10 28, .pop 1 28 30 28,
      -- Finish only with one term above one context, with no extra frame.
      .pop 1 28 29 28, .halt false, .pop 1 28 28 31,
      .pop 1 28 28 12, .pop 1 28 28 32, .peek 1 33 28 28, .halt true,
      -- K enters at label 17. S pops its extra type before entering K.
      .pop 1 28 35 28, .pop 1 28 10 28, .pop 1 28 9 28]
    listing[q]

private def framingDecision (bits : List Bool) : Option Bool :=
  (StackMachine.runInput syntaxFrameMachine (16 * bits.length + 8) bits).map Prod.fst

private def frameRank (q : Fin (syntaxFrameMachine.states + 1)) : Nat :=
  let ranks : Vector Nat 37 := #v[6, 2, 2, 2, 2, 2, 2, 2, 2, 8, 8, 7, 7, 12, 11,
    14, 13, 12, 11, 12, 11, 10, 10, 9, 10, 9, 9, 5, 1, 4, 8, 3, 2, 1, 10, 9, 9]
  ranks[q]

private def decreasesWithoutInput (q : Fin (syntaxFrameMachine.states + 1)) : Prop :=
  let low (p : Fin (syntaxFrameMachine.states + 1)) := frameRank p < frameRank q
  match syntaxFrameMachine.code q with
  | .halt _ => True
  | .goto p => low p
  | .push r _ p => r ≠ 0 ∧ low p
  | .pop r e z o => low e ∧ (r ≠ 0 → low z ∧ low o)
  | .peek _ e z o => low e ∧ low z ∧ low o

private theorem rank_bounds (q : Fin (syntaxFrameMachine.states + 1)) :
    0 < frameRank q ∧ frameRank q ≤ 14 := by
  fin_cases q <;> decide +kernel

private instance (q : Fin (syntaxFrameMachine.states + 1)) :
    Decidable (decreasesWithoutInput q) := by
  unfold decreasesWithoutInput
  split <;> infer_instance

private theorem decreases_finite (q : Fin (syntaxFrameMachine.states + 1)) :
    decreasesWithoutInput q := by
  fin_cases q <;> decide +kernel

/-- The source pass always halts on a finite input stream, including when a
header, an index, or the final frame stack is malformed. -/
theorem syntaxFrameMachine_total (input : List Bool) :
    ∃ out, StackMachine.runInput syntaxFrameMachine (16 * input.length + 8) input = some out := by
  let M := syntaxFrameMachine
  let cost (c : StackMachine.Config M) := 16 * (c.registers 0).length + frameRank c.state
  have reaches : ∀ (fuel : Nat) (c : StackMachine.Config M), cost c ≤ fuel →
      ∃ out, StackMachine.run M fuel c = some out := by
    intro fuel
    induction fuel with
    | zero =>
      intro c small
      have positive := (rank_bounds c.state).1
      dsimp only [cost] at small
      omega
    | succ fuel ih =>
      intro c enough
      have smaller {next : StackMachine.Config M} (h : cost next < cost c) :
          ∃ out, StackMachine.run M fuel next = some out :=
        ih next (by omega)
      have unchanged (p : Fin (M.states + 1)) (s : StackMachine.Registers M.stacks)
          (h : s 0 = c.registers 0) (drop : frameRank p < frameRank c.state) :
          cost ⟨p, s⟩ < cost c := by
        change 16 * (s 0).length + frameRank p < _
        simp only [cost, h]
        omega
      have falls := decreases_finite c.state
      unfold decreasesWithoutInput at falls
      cases op : syntaxFrameMachine.code c.state with
      | halt b =>
        exact ⟨(b, c.registers), by simp only [M, StackMachine.run, op]⟩
      | goto p =>
        rw [op] at falls
        simp only [M, StackMachine.run, op]
        exact smaller (unchanged p c.registers rfl falls)
      | push j b p =>
        rw [op] at falls
        simp only [M, StackMachine.run, op]
        exact smaller (unchanged p _ (StackMachine.set_other c.registers (Ne.symm falls.1) _) falls.2)
      | peek j e z o =>
        rw [op] at falls
        simp only [M, StackMachine.run, op]
        apply smaller
        cases read : c.registers j with
        | nil => simpa only [StackMachine.branch, read] using unchanged e c.registers rfl falls.1
        | cons b rest =>
          cases b
          · simpa only [StackMachine.branch, read] using unchanged z c.registers rfl falls.2.1
          · simpa only [StackMachine.branch, read] using unchanged o c.registers rfl falls.2.2
      | pop j e z o =>
        rw [op] at falls
        simp only [M, StackMachine.run, op]
        apply smaller
        by_cases isInput : j = 0
        · subst j
          cases read : c.registers 0 with
          | nil =>
            simpa only [read, StackMachine.branch, List.tail_nil] using unchanged e
              (StackMachine.set c.registers 0 []) (by simp [read]) falls.1
          | cons b rest =>
            let p := StackMachine.branch (b :: rest) e z o
            have short := (rank_bounds p).2
            have hcost : cost ⟨p, StackMachine.set c.registers 0 rest⟩ < cost c := by
              simp only [cost, StackMachine.set_same, read, List.length_cons]
              omega
            simpa only [p, read, List.tail_cons] using hcost
        · have hsame := StackMachine.set_other c.registers (Ne.symm isInput) (c.registers j).tail
          cases read : c.registers j with
          | nil =>
            simpa only [read, StackMachine.branch] using unchanged e _ hsame falls.1
          | cons b rest =>
            rcases falls.2 isInput with ⟨low, high⟩
            cases b
            · simpa only [read, StackMachine.branch] using unchanged z _ hsame low
            · simpa only [read, StackMachine.branch] using unchanged o _ hsame high
  apply reaches (16 * input.length + 8) (StackMachine.initial M input)
  change 16 * input.length + 6 ≤ _
  omega

-- The left-hand side is the actual finite program, including end-of-stream.
example : framingDecision [true, true, false, false, true, false, false] = some true := by
  decide +kernel

example : framingDecision [true, true, false, false, true, false, true, true] = some false := by
  decide +kernel

example : framingDecision [true, true, false, true, false, true] = some false := by
  decide +kernel

example : framingDecision
    [true, true, false, false, false, false, false, false, false, false, false, false, true, true] =
    some true := by
  decide +kernel

example : framingDecision ([true, true, false] ++
    List.replicate 8 false ++ [false, false, true] ++ List.replicate 8 false ++ [true, false, false]) =
    some true := by
  decide +kernel

example : framingDecision [true, true, false, true, true, false, false, true, false, false] =
    some false := by
  decide +kernel

/-- The framing pass alone compiles to 1531 control states. -/
theorem syntaxFrameMachine_state_count :
    (StackCompile.compile syntaxFrameMachine).states + 1 = 1531 := by
  rw [targetStateCount]
  decide +kernel

/-- The framing pass runs on the actual word tape within the control budget.
Its Boolean observation distinguishes complete syntax from a framing failure. -/
theorem syntaxFrameMachine_word_halt (input : List Bool) :
    let m := StackCompile.compile syntaxFrameMachine
    let fits : m.states + 1 ≤ 4096 := by rw [syntaxFrameMachine_state_count]; decide
    let program := WordNetwork.compile m fits
    ∃ time tape b, time ≤ StackCompile.budget syntaxFrameMachine input.length (16 * input.length + 8) ∧
      WordNetwork.run program time (WordNetwork.initial program input) =
        some (.inr (b, WordNetwork.encodeTape tape)) ∧
      (WordNetwork.encodeTape tape).size ≤ input.length + 2 * time := by
  obtain ⟨out, h⟩ := syntaxFrameMachine_total input
  have fits : (StackCompile.compile syntaxFrameMachine).states + 1 ≤ 4096 :=
    (fitsStateWord syntaxFrameMachine).mpr (by decide +kernel)
  obtain ⟨time, tape, bound, halt, _, size⟩ := run_word_network syntaxFrameMachine
    (16 * input.length + 8) input fits out h
  exact ⟨time, tape, out.1, bound, halt, size⟩

end D5.S0.Rewriting.TypedSKStackCompile

namespace D5.S0.Rewriting.TypedSKCheckMachine

open Complexity

private def asOp {k n : Nat} :
    StackMachine.Instruction k n → StackProgram.Op k (Fin (n + 1))
  | .halt decision => .halt decision
  | .goto next => .goto next
  | .push r b next => .push r b next
  | .pop r e z o => .pop r e z o
  | .peek r e z o => .peek r e z o

def asProgram (m : StackMachine.Machine) :
    StackProgram.Program m.stacks (Fin (m.states + 1)) :=
  ⟨m.start, fun q => asOp (m.code q)⟩

private theorem asOp_compileOp {k n : Nat} (op : StackProgram.Op k (Fin (n + 1))) :
    asOp (StackProgram.compileOp (.fin n) op) = op := by
  cases op <;> rfl

theorem op_eq_of_compiled_eq {k n : Nat} {left right : StackProgram.Op k (Fin (n + 1))}
    (h : StackProgram.compileOp (.fin n) left = StackProgram.compileOp (.fin n) right) :
    left = right :=
  (asOp_compileOp left).symm.trans
    ((congrArg (asOp (k := k) (n := n)) h).trans (asOp_compileOp right))

theorem asProgram_run (m : StackMachine.Machine) (fuel : Nat)
    (q : Fin (m.states + 1)) (r : StackMachine.Registers m.stacks) :
    StackProgram.run (asProgram m) fuel q r = StackMachine.run m fuel ⟨q, r⟩ := by
  induction fuel generalizing q r with
  | zero => rfl
  | succ fuel ih =>
    have operation : (asProgram m).code q = asOp (m.code q) := rfl
    cases code : m.code q <;>
      simp only [StackProgram.run, StackProgram.step, operation, StackMachine.run, code, asOp, ih]

end D5.S0.Rewriting.TypedSKCheckMachine
