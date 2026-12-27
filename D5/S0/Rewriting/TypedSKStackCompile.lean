/- GID: D5/S0/Rewriting/TypedSKStackCompile
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKStackCompile
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The existing stack compiler's concrete state budget for a word-network checker. -/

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

private theorem run_size_bound (m : Machine) (fuel : Nat) (c : Config m)
    (out : Bool × Tape) (h : run m fuel c = some out) :
    out.2.size ≤ c.tape.size + 2 * fuel := by
  induction fuel generalizing c with
  | zero => cases h
  | succ n ih =>
    rw [run_succ, step] at h
    cases hs : m.code c.state c.tape.read with
    | halt b =>
      rw [hs] at h
      cases Option.some.inj h
      change c.tape.size ≤ c.tape.size + 2 * (n + 1)
      omega
    | step a d q =>
      rw [hs] at h
      have next : out.2.size ≤ ((c.tape.write a).move d).size + 2 * n :=
        ih ⟨q, (c.tape.write a).move d⟩ h
      have growth := Tape.move_write_size_le a d c.tape
      omega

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
  have size := run_size_bound m time (initial m input) (out.1, tape) runInitial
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
  have fits : (StackCompile.compile syntaxFrameMachine).states + 1 ≤ 4096 := by
    rw [syntaxFrameMachine_state_count]
    decide
  obtain ⟨time, tape, bound, halt, _, size⟩ := run_word_network syntaxFrameMachine
    (16 * input.length + 8) input fits out h
  exact ⟨time, tape, out.1, bound, halt, size⟩

/-- An internal type frame escapes each payload bit with a zero. A one
at the next pair boundary terminates the frame. -/
def frameBits : List Bool → List Bool
  | [] => [true]
  | bit :: rest => false :: bit :: frameBits rest

/-- Compare and consume two framed bit strings. This component processes
only the top frame of each stack and stops on the first mismatch. -/
def frameComparison : StackMachine.Machine where
  «stacks» := 1
  states := 8
  start := 0
  code q :=
    let instructions : Vector (StackMachine.Instruction 1 8) 9 := #v[
      .pop 0 8 1 6, .pop 0 8 2 3, .pop 1 8 4 8, .pop 1 8 5 8, .pop 1 8 0 8,
      .pop 1 8 8 0, .pop 1 8 8 7, .halt true, .halt false]
    instructions[q]

def pairRegisters (left right : List Bool) : StackMachine.Registers 1 :=
  fun j => if j = 0 then left else right

private theorem readLeft (xs ys : List Bool) : pairRegisters xs ys 0 = xs := rfl

private theorem readRight (xs ys : List Bool) : pairRegisters xs ys 1 = ys := rfl

private theorem setLeft (xs ys replace : List Bool) :
    StackMachine.set (pairRegisters xs ys) 0 replace = pairRegisters replace ys := by
  funext j
  by_cases hj : j = 0 <;> simp [StackMachine.set, pairRegisters, hj]

private theorem setRight (xs ys replace : List Bool) :
    StackMachine.set (pairRegisters xs ys) 1 replace = pairRegisters xs replace := by
  funext j
  fin_cases j <;> rfl

private theorem comparePopLeft (q e z o : Fin 9) (op : frameComparison.code q = .pop 0 e z o)
    (xs ys : List Bool) (fuel : Nat) :
    StackMachine.run frameComparison (fuel + 1) ⟨q, pairRegisters xs ys⟩ =
      StackMachine.run frameComparison fuel
        ⟨StackMachine.branch xs e z o, pairRegisters xs.tail ys⟩ := by
  simp only [StackMachine.run, op]
  erw [readLeft, setLeft]

private theorem comparePopRight (q e z o : Fin 9) (op : frameComparison.code q = .pop 1 e z o)
    (xs ys : List Bool) (fuel : Nat) :
    StackMachine.run frameComparison (fuel + 1) ⟨q, pairRegisters xs ys⟩ =
      StackMachine.run frameComparison fuel
        ⟨StackMachine.branch ys e z o, pairRegisters xs ys.tail⟩ := by
  simp only [StackMachine.run, op]
  erw [readRight, setRight]

private theorem compareEqualBit (bit : Bool) (xs ys : List Bool) (fuel : Nat) :
    StackMachine.run frameComparison (fuel + 4)
      ⟨0, pairRegisters (false :: bit :: xs) (false :: bit :: ys)⟩ =
      StackMachine.run frameComparison fuel ⟨0, pairRegisters xs ys⟩ := by
  cases bit
  · exact (comparePopLeft 0 8 1 6 rfl (false :: false :: xs) (false :: false :: ys) (fuel + 3)).trans
      ((comparePopLeft 1 8 2 3 rfl (false :: xs) (false :: false :: ys) (fuel + 2)).trans
        ((comparePopRight 2 8 4 8 rfl xs (false :: false :: ys) (fuel + 1)).trans
          (comparePopRight 4 8 0 8 rfl xs (false :: ys) fuel)))
  · exact (comparePopLeft 0 8 1 6 rfl (false :: true :: xs) (false :: true :: ys) (fuel + 3)).trans
      ((comparePopLeft 1 8 2 3 rfl (true :: xs) (false :: true :: ys) (fuel + 2)).trans
        ((comparePopRight 3 8 5 8 rfl xs (false :: true :: ys) (fuel + 1)).trans
          (comparePopRight 5 8 8 0 rfl xs (true :: ys) fuel)))

/-- At equal inputs the comparator halts after four steps per payload bit
plus the two terminator reads and the halt. It leaves both suffixes intact. -/
theorem frameComparison_agree (payload left right : List Bool) :
    StackMachine.run frameComparison (4 * payload.length + 3)
      ⟨0, pairRegisters (frameBits payload ++ left) (frameBits payload ++ right)⟩ =
      some (true, pairRegisters left right) := by
  induction payload with
  | nil =>
    simp [StackMachine.run, frameComparison, frameBits, StackMachine.branch, readLeft, readRight,
      setLeft, setRight]
  | cons bit payload ih =>
    have fuel : 4 * (bit :: payload).length + 3 = (4 * payload.length + 3) + 4 := by
      simp only [List.length_cons]
      omega
    simpa only [fuel, frameBits, List.cons_append, compareEqualBit] using ih

/-- Over complete internal frames the actual decision is equality of their
bit strings. The same bound suffices for unequal lengths and unequal bits. -/
theorem frameComparison_exact (first second left right : List Bool) :
    (StackMachine.run frameComparison (4 * first.length + 3)
      ⟨0, pairRegisters (frameBits first ++ left) (frameBits second ++ right)⟩).map Prod.fst =
      some (decide (first = second)) := by
  induction first generalizing second with
  | nil =>
    cases second <;>
      simp [StackMachine.run, frameComparison, frameBits, StackMachine.branch,
        pairRegisters, setLeft, setRight]
  | cons bit first ih =>
    have fuel : 4 * (bit :: first).length + 3 = (4 * first.length + 3) + 4 := by
      simp only [List.length_cons]
      omega
    rw [fuel]
    cases second with
    | nil =>
      cases bit <;>
        simp [StackMachine.run, frameComparison, frameBits, StackMachine.branch,
          pairRegisters, setLeft, setRight]
    | cons other second =>
      by_cases head : bit = other
      · subst other
        simpa only [frameBits, List.cons_append, compareEqualBit, List.cons.injEq, eq_self,
          true_and] using ih second
      · cases bit <;> cases other <;>
          simp_all [StackMachine.run, frameComparison, frameBits, StackMachine.branch,
            pairRegisters, setLeft, setRight]

example :
    (StackMachine.run frameComparison 5
      ⟨0, pairRegisters (frameBits [false]) (frameBits [true])⟩).map Prod.fst = some false := by
  decide +kernel

/-- Internal type trees use a prefix tag and a unary atom name. This
representation is used for splits within the checker. The external
stream continues to use the annotated SK codec. -/
def typePrefix : TypedSK.Ty → List Bool
  | .atom n => false :: (List.replicate n true ++ [false])
  | .arr a b => true :: (typePrefix a ++ typePrefix b)

private theorem unary_exact (n m : Nat) (xs ys : List Bool)
    (eq : List.replicate n true ++ false :: xs = List.replicate m true ++ false :: ys) :
    n = m ∧ xs = ys := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      exact ⟨rfl, (List.cons.inj eq).2⟩
    | succ m =>
      have head : false = true := (List.cons.inj eq).1
      contradiction
  | succ n ih =>
    cases m with
    | zero =>
      have head : true = false := (List.cons.inj eq).1
      contradiction
    | succ m =>
      obtain ⟨rfl, tails⟩ := ih m (List.cons.inj eq).2
      exact ⟨rfl, tails⟩

private theorem prefix_exact (a b : TypedSK.Ty) (xs ys : List Bool)
    (eq : typePrefix a ++ xs = typePrefix b ++ ys) : a = b ∧ xs = ys := by
  induction a generalizing b xs ys with
  | atom n =>
    cases b with
    | atom m =>
      have payload := (List.cons.inj eq).2
      change (List.replicate n true ++ [false]) ++ xs =
        (List.replicate m true ++ [false]) ++ ys at payload
      have words : List.replicate n true ++ false :: xs =
          List.replicate m true ++ false :: ys := by
        simpa only [List.append_assoc, List.singleton_append] using payload
      obtain ⟨rfl, tails⟩ := unary_exact n m xs ys words
      exact ⟨rfl, tails⟩
    | arr l r =>
      have head : false = true := (List.cons.inj eq).1
      contradiction
  | arr l r hl hr =>
    cases b with
    | atom n =>
      have head : true = false := (List.cons.inj eq).1
      contradiction
    | arr l' r' =>
      have payload := (List.cons.inj eq).2
      change (typePrefix l ++ typePrefix r) ++ xs =
        (typePrefix l' ++ typePrefix r') ++ ys at payload
      have words : typePrefix l ++ (typePrefix r ++ xs) =
          typePrefix l' ++ (typePrefix r' ++ ys) := by
        simpa only [List.append_assoc] using payload
      obtain ⟨rfl, rest⟩ := hl l' _ _ words
      obtain ⟨rfl, tails⟩ := hr r' _ _ rest
      exact ⟨rfl, tails⟩

/-- The finite comparator checks complete type trees in the internal
framing. Unary atom names and arbitrary arrow nesting are preserved. -/
theorem frameComparison_type_eq (a b : TypedSK.Ty) (left right : List Bool) :
    (StackMachine.run frameComparison (4 * (typePrefix a).length + 3)
      ⟨0, pairRegisters (frameBits (typePrefix a) ++ left)
        (frameBits (typePrefix b) ++ right)⟩).map Prod.fst =
      some (decide (a = b)) := by
  rw [frameComparison_exact]
  by_cases same : a = b
  · subst b
    simp
  · have different : typePrefix a ≠ typePrefix b := by
      intro eq
      exact same (prefix_exact a b [] [] (congrArg (fun x => x ++ []) eq)).1
    simp [same, different]

def prefixCost : TypedSK.Ty → Nat
  | .atom n => 2 * n + 5
  | .arr a b => prefixCost a + prefixCost b + 5

private def typeSegmentFor (delimited : Bool) : StackProgram.Program 2 (Fin 12) where
  start := 11
  code q :=
    let instructions : Vector (StackProgram.Op 2 (Fin 12)) 12 := #v[
      .pop 2 8 (if delimited then 8 else 9) 1, .pop 0 9 2 5, .push 1 false 3, .pop 0 9 4 7,
      .push 1 false 0, .push 1 true 6, .push 2 true 10, .push 1 true 3,
      .halt true, .halt false, .push 2 true 0, .push 2 true 0]
    instructions[q]

/-- Move a single type out of a concatenation of internal prefix words.
Register 2 counts the subtrees still to be traversed. Moving an arrow
consumes one marker and adds two. The selected word is written in reverse
bit order on register 1, ready for a transfer back to forward order. -/
def typeSegmentProgram : StackProgram.Program 2 (Fin 12) := typeSegmentFor false

/-- In the shared packet reader the counter has a delimiter below its
markers, immediately above the caller's saved return codes. -/
def delimitedTypeSegment : StackProgram.Program 2 (Fin 12) := typeSegmentFor true

def segmentSlots (src dst pending : List Bool) : StackMachine.Registers 2 :=
  fun slot => if slot = 0 then src else if slot = 1 then dst else pending

private theorem segment_read_src (src dst pending : List Bool) :
    segmentSlots src dst pending 0 = src := rfl

private theorem segment_read_dst (src dst pending : List Bool) :
    segmentSlots src dst pending 1 = dst := rfl

private theorem segment_read_pending (src dst pending : List Bool) :
    segmentSlots src dst pending 2 = pending := rfl

private theorem segment_set_src (src dst pending bits : List Bool) :
    StackMachine.set (segmentSlots src dst pending) 0 bits = segmentSlots bits dst pending := by
  funext slot
  by_cases h : slot = 0 <;> simp [segmentSlots, StackMachine.set, h]

private theorem segment_set_dst (src dst pending bits : List Bool) :
    StackMachine.set (segmentSlots src dst pending) 1 bits = segmentSlots src bits pending := by
  funext slot
  by_cases h : slot = 1 <;> simp [segmentSlots, StackMachine.set, h]

private theorem segment_set_pending (src dst pending bits : List Bool) :
    StackMachine.set (segmentSlots src dst pending) 2 bits = segmentSlots src dst bits := by
  funext slot
  fin_cases slot <;> rfl

attribute [local simp] segment_read_src segment_read_dst segment_read_pending
  segment_set_src segment_set_dst segment_set_pending

private theorem segment_atom_name (delimited : Bool) (n fuel : Nat) (rest saved pending : List Bool) :
    StackProgram.run (typeSegmentFor delimited) (fuel + (2 * n + 2)) 3
        (segmentSlots (List.replicate n true ++ false :: rest) saved pending) =
      StackProgram.run (typeSegmentFor delimited) fuel 0
        (segmentSlots rest (false :: (List.replicate n true ++ saved)) pending) := by
  induction n generalizing saved with
  | zero =>
    simp [StackProgram.run, StackProgram.step, typeSegmentFor, StackMachine.branch]
  | succ n ih =>
    have time : fuel + (2 * (n + 1) + 2) = (fuel + (2 * n + 2)) + 2 := by omega
    rw [time]
    have take : List.replicate (n + 1) true ++ false :: rest =
        true :: (List.replicate n true ++ false :: rest) := rfl
    have two :
        StackProgram.run (typeSegmentFor delimited) ((fuel + (2 * n + 2)) + 2) 3
            (segmentSlots (true :: (List.replicate n true ++ false :: rest)) saved pending) =
          StackProgram.run (typeSegmentFor delimited) (fuel + (2 * n + 2)) 3
            (segmentSlots (List.replicate n true ++ false :: rest) (true :: saved) pending) := by
      simp [StackProgram.run, StackProgram.step, typeSegmentFor, StackMachine.branch]
    have put : List.replicate (n + 1) true ++ saved =
        List.replicate n true ++ true :: saved := by
      rw [List.replicate_succ', List.append_assoc] <;> rfl
    rw [take, two, ih, put]

private theorem segment_prefix (delimited : Bool) (a : TypedSK.Ty) (fuel : Nat)
    (rest saved pending : List Bool) :
    StackProgram.run (typeSegmentFor delimited) (fuel + prefixCost a) 0
        (segmentSlots (typePrefix a ++ rest) saved (true :: pending)) =
      StackProgram.run (typeSegmentFor delimited) fuel 0
        (segmentSlots rest ((typePrefix a).reverse ++ saved) pending) := by
  induction a generalizing fuel rest saved pending with
  | atom n =>
    have time : fuel + prefixCost (.atom n) = (fuel + (2 * n + 2)) + 3 := by
      simp only [prefixCost]
      omega
    rw [time]
    have three :
        StackProgram.run (typeSegmentFor delimited) ((fuel + (2 * n + 2)) + 3) 0
            (segmentSlots (typePrefix (.atom n) ++ rest) saved (true :: pending)) =
          StackProgram.run (typeSegmentFor delimited) (fuel + (2 * n + 2)) 3
            (segmentSlots (List.replicate n true ++ false :: rest) (false :: saved) pending) := by
      simp [typePrefix, List.append_assoc, StackProgram.run, StackProgram.step,
        typeSegmentFor, StackMachine.branch]
    rw [three, segment_atom_name]
    simp [typePrefix, List.reverse_append, List.reverse_cons, List.append_assoc]
  | arr a b ha hb =>
    have time : fuel + prefixCost (.arr a b) = (fuel + prefixCost b + prefixCost a) + 5 := by
      simp only [prefixCost]
      omega
    rw [time]
    have five :
        StackProgram.run (typeSegmentFor delimited) ((fuel + prefixCost b + prefixCost a) + 5) 0
            (segmentSlots (typePrefix (.arr a b) ++ rest) saved (true :: pending)) =
          StackProgram.run (typeSegmentFor delimited) (fuel + prefixCost b + prefixCost a) 0
            (segmentSlots (typePrefix a ++ (typePrefix b ++ rest))
              (true :: saved) (true :: true :: pending)) := by
      simp [typePrefix, List.append_assoc, StackProgram.run, StackProgram.step,
        typeSegmentFor, StackMachine.branch]
    rw [five, ha, hb]
    simp [typePrefix, List.reverse_append, List.reverse_cons, List.append_assoc]

/-- The splitter consumes the complete first type, keeps every suffix bit,
and clears the temporary counter. An application can split its function
type at the domain boundary without re-parsing its argument. -/
theorem typeSegment_run (ty : TypedSK.Ty) (rest saved : List Bool) :
    StackProgram.run typeSegmentProgram ((2 + prefixCost ty) + 1) typeSegmentProgram.start
        (segmentSlots (typePrefix ty ++ rest) saved []) =
      some (true, segmentSlots rest ((typePrefix ty).reverse ++ saved) []) := by
  have start :
      StackProgram.run typeSegmentProgram ((2 + prefixCost ty) + 1) typeSegmentProgram.start
          (segmentSlots (typePrefix ty ++ rest) saved []) =
        StackProgram.run typeSegmentProgram (2 + prefixCost ty) 0
          (segmentSlots (typePrefix ty ++ rest) saved [true]) := by
    simp [StackProgram.run, StackProgram.step, typeSegmentProgram, typeSegmentFor]
  rw [start]
  change StackProgram.run (typeSegmentFor false) (2 + prefixCost ty) 0 _ = _
  rw [segment_prefix]
  simp [StackProgram.run, StackProgram.step, typeSegmentFor, StackMachine.branch]

/-- The delimited splitter retains all of the caller's return code bits
below the counter and preserves the complete type and suffix. -/
theorem delimitedTypeSegment_run (ty : TypedSK.Ty) (rest saved pending : List Bool) :
    StackProgram.run delimitedTypeSegment (2 + prefixCost ty + 1) delimitedTypeSegment.start
      (segmentSlots (typePrefix ty ++ rest) saved (false :: pending)) =
      some (true, segmentSlots rest ((typePrefix ty).reverse ++ saved) pending) := by
  have start :
      StackProgram.run delimitedTypeSegment (2 + prefixCost ty + 1) delimitedTypeSegment.start
          (segmentSlots (typePrefix ty ++ rest) saved (false :: pending)) =
        StackProgram.run (typeSegmentFor true) (2 + prefixCost ty) 0
          (segmentSlots (typePrefix ty ++ rest) saved (true :: false :: pending)) := by
    simp [StackProgram.run, StackProgram.step, delimitedTypeSegment, typeSegmentFor]
  rw [start, segment_prefix]
  simp [StackProgram.run, StackProgram.step, typeSegmentFor, StackMachine.branch]

private def indexSelect (delimited : Bool) : StackProgram.Program 3 (Fin 15) where
  start := 0
  code q :=
    let code : Vector (StackProgram.Op 3 (Fin 15)) 15 := #v[
      .pop 1 7 (if delimited then 7 else 14) 1,
      .pop 0 14 2 6, .push 2 false 3, .pop 0 14 4 5,
      .push 2 false 1, .push 2 true 1, .push 2 true 0,
      .pop 0 14 8 12, .push 3 false 9, .pop 0 14 10 11,
      .push 3 false 7, .push 3 true 7, .push 3 true 13,
      .halt true, .halt false]
    code[q]

/-- Select an internal frame by unary index. The input and the index are
in registers 0 and 1. Skipped frames go to register 2 and the selected
frame goes to register 3. Both destinations receive bits in reverse. -/
def frameIndexProgram : StackProgram.Program 3 (Fin 15) := indexSelect false

def indexSlots (input index saved selected : List Bool) : StackMachine.Registers 3 :=
  fun r => if r = 0 then input else if r = 1 then index else if r = 2 then saved else selected

private theorem index_read_input (input index saved selected : List Bool) :
    indexSlots input index saved selected 0 = input := rfl

private theorem index_read_index (input index saved selected : List Bool) :
    indexSlots input index saved selected 1 = index := rfl

private theorem index_read_saved (input index saved selected : List Bool) :
    indexSlots input index saved selected 2 = saved := rfl

private theorem index_read_selected (input index saved selected : List Bool) :
    indexSlots input index saved selected 3 = selected := rfl

private theorem index_set_input (input index saved selected value : List Bool) :
    StackMachine.set (indexSlots input index saved selected) 0 value =
      indexSlots value index saved selected := by
  funext r
  fin_cases r <;> rfl

private theorem index_set_index (input index saved selected value : List Bool) :
    StackMachine.set (indexSlots input index saved selected) 1 value =
      indexSlots input value saved selected := by
  funext r
  fin_cases r <;> rfl

private theorem index_set_saved (input index saved selected value : List Bool) :
    StackMachine.set (indexSlots input index saved selected) 2 value =
      indexSlots input index value selected := by
  funext r
  fin_cases r <;> rfl

private theorem index_set_selected (input index saved selected value : List Bool) :
    StackMachine.set (indexSlots input index saved selected) 3 value =
      indexSlots input index saved value := by
  funext r
  fin_cases r <;> rfl

attribute [local simp] index_read_input index_read_index index_read_saved index_read_selected
  index_set_input index_set_index index_set_saved index_set_selected

private theorem index_move_bit (picked bit : Bool) (fuel : Nat) (delimited : Bool)
    (input index saved selected : List Bool) :
    StackProgram.run (indexSelect delimited) (fuel + 4) (if picked then 7 else 1)
      (indexSlots (false :: bit :: input) index saved selected) =
    StackProgram.run (indexSelect delimited) fuel (if picked then 7 else 1)
      (indexSlots input index (if picked then saved else bit :: false :: saved)
        (if picked then bit :: false :: selected else selected)) := by
  cases picked <;> cases bit <;>
    simp [indexSelect, StackProgram.run, StackProgram.step, StackMachine.branch]

private theorem index_move_frame (picked : Bool) (payload : List Bool) (fuel : Nat)
    (delimited : Bool)
    (input index saved selected : List Bool) :
    StackProgram.run (indexSelect delimited) (fuel + (4 * payload.length + 2))
        (if picked then 7 else 1) (indexSlots (frameBits payload ++ input) index saved selected) =
      StackProgram.run (indexSelect delimited) fuel (if picked then 13 else 0)
        (indexSlots input index
          (if picked then saved else (frameBits payload).reverse ++ saved)
          (if picked then (frameBits payload).reverse ++ selected else selected)) := by
  induction payload generalizing saved selected with
  | nil =>
    cases picked <;>
      simp [indexSelect, StackProgram.run, StackProgram.step, StackMachine.branch, frameBits]
  | cons bit rest ih =>
    have time : fuel + (4 * (bit :: rest).length + 2) = (fuel + (4 * rest.length + 2)) + 4 := by
      simp only [List.length_cons]
      omega
    simp only [time, frameBits, List.cons_append, index_move_bit]
    cases picked
    · simpa [List.reverse_cons, List.append_assoc] using ih (bit :: false :: saved) selected
    · simpa [List.reverse_cons, List.append_assoc] using ih saved (bit :: false :: selected)

private theorem index_skip_frame (payload : List Bool) (fuel : Nat) (delimited : Bool)
    (input index saved selected : List Bool) :
    StackProgram.run (indexSelect delimited) (fuel + (4 * payload.length + 2)) 1
      (indexSlots (frameBits payload ++ input) index saved selected) =
    StackProgram.run (indexSelect delimited) fuel 0
      (indexSlots input index ((frameBits payload).reverse ++ saved) selected) :=
  index_move_frame false payload fuel delimited input index saved selected

private theorem index_pick_frame (payload : List Bool) (fuel : Nat) (delimited : Bool)
    (input index saved selected : List Bool) :
    StackProgram.run (indexSelect delimited) (fuel + (4 * payload.length + 2)) 7
      (indexSlots (frameBits payload ++ input) index saved selected) =
    StackProgram.run (indexSelect delimited) fuel 13
      (indexSlots input index saved ((frameBits payload).reverse ++ selected)) :=
  index_move_frame true payload fuel delimited input index saved selected

private def skippedFrameCost : List (List Bool) → Nat
  | [] => 0
  | frame :: frames => skippedFrameCost frames + (4 * frame.length + 3)

/-- The selector consumes one encoded frame for every unary index bit and
puts those frames in a reversible order on the saved stack. The first
frame at index zero is left in the input for the next instruction. -/
private theorem index_skip (frames : List (List Bool)) (fuel : Nat)
    (input saved selected : List Bool) (delimited : Bool) (afterIndex : List Bool) :
    StackProgram.run (indexSelect delimited) (fuel + skippedFrameCost frames) 0
        (indexSlots (frames.flatMap frameBits ++ input) (List.replicate frames.length true ++ afterIndex)
          saved selected) =
      StackProgram.run (indexSelect delimited) fuel 0
        (indexSlots input afterIndex ((frames.flatMap frameBits).reverse ++ saved) selected) := by
  induction frames generalizing saved with
  | nil => rfl
  | cons frame frames ih =>
    have time : fuel + skippedFrameCost (frame :: frames) =
        ((fuel + skippedFrameCost frames) + (4 * frame.length + 2)) + 1 := by
      simp only [skippedFrameCost]
      omega
    rw [time]
    have pop :
        StackProgram.run (indexSelect delimited) (((fuel + skippedFrameCost frames) +
            (4 * frame.length + 2)) + 1) 0
          (indexSlots ((frame :: frames).flatMap frameBits ++ input)
            (List.replicate (frame :: frames).length true ++ afterIndex) saved selected) =
          StackProgram.run (indexSelect delimited) ((fuel + skippedFrameCost frames) +
            (4 * frame.length + 2)) 1
            (indexSlots (frameBits frame ++ (frames.flatMap frameBits ++ input))
              (List.replicate frames.length true ++ afterIndex) saved selected) := by
      simp [indexSelect, StackProgram.run, StackProgram.step, StackMachine.branch,
        List.replicate_succ, List.append_assoc]
    rw [pop]
    rw [index_skip_frame frame (fuel + skippedFrameCost frames) delimited]
    simpa [List.reverse_append, List.append_assoc] using
      ih ((frameBits frame).reverse ++ saved)

/-- The exact indexed selection on complete internal frames, with
the frame after the skipped prefix read from the input stack. -/
theorem frameIndex_hit (earlier : List (List Bool)) (payload rest saved output : List Bool) :
    StackProgram.run frameIndexProgram (4 * payload.length + 4 + skippedFrameCost earlier)
        frameIndexProgram.start
        (indexSlots (earlier.flatMap frameBits ++ (frameBits payload ++ rest))
          (List.replicate earlier.length true) saved output) =
      some (true, indexSlots rest [] ((earlier.flatMap frameBits).reverse ++ saved)
        ((frameBits payload).reverse ++ output)) := by
  rw [← List.append_nil (List.replicate earlier.length true)]
  change StackProgram.run (indexSelect false) (4 * payload.length + 4 + skippedFrameCost earlier) 0
    (indexSlots _ _ _ _) = _
  rw [index_skip]
  have time : 4 * payload.length + 4 = (1 + (4 * payload.length + 2)) + 1 := by omega
  rw [time]
  have pop :
      StackProgram.run (indexSelect false) ((1 + (4 * payload.length + 2)) + 1) 0
        (indexSlots (frameBits payload ++ rest) [] ((earlier.flatMap frameBits).reverse ++ saved) output) =
        StackProgram.run (indexSelect false) (1 + (4 * payload.length + 2)) 7
          (indexSlots (frameBits payload ++ rest) [] ((earlier.flatMap frameBits).reverse ++ saved)
            output) := by
    simp [indexSelect, StackProgram.run, StackProgram.step, StackMachine.branch]
  rw [pop, index_pick_frame payload 1 false] <;> rfl

/-- The selector rejects an index at or beyond the end of the context.
The bound counts the complete skipped frames and the final failed read. -/
theorem frameIndex_miss (frames : List (List Bool)) (extra : Nat) (saved output : List Bool) :
    ∃ registers, StackProgram.run frameIndexProgram (3 + skippedFrameCost frames)
      frameIndexProgram.start (indexSlots (frames.flatMap frameBits)
        (List.replicate (frames.length + extra) true) saved output) = some (false, registers) := by
  change ∃ registers, StackProgram.run (indexSelect false) (3 + skippedFrameCost frames) 0
    (indexSlots (frames.flatMap frameBits) (List.replicate (frames.length + extra) true) saved output) =
      some (false, registers)
  rw [List.replicate_add, ← List.append_nil (frames.flatMap frameBits), index_skip]
  cases extra <;>
    simp [indexSelect, StackProgram.run, StackProgram.step, StackMachine.branch, List.replicate_succ]

private theorem frameIndex_delimited_hit (earlier : List (List Bool))
    (payload rest suffix : List Bool) :
    StackProgram.run (indexSelect true) (4 * payload.length + 4 + skippedFrameCost earlier) 0
      (indexSlots (earlier.flatMap frameBits ++ (frameBits payload ++ rest))
        (List.replicate earlier.length true ++ false :: suffix) [] []) =
    some (true, indexSlots rest suffix (earlier.flatMap frameBits).reverse
      (frameBits payload).reverse) := by
  rw [index_skip]
  have time : 4 * payload.length + 4 = (1 + (4 * payload.length + 2)) + 1 := by omega
  rw [time]
  have pop :
      StackProgram.run (indexSelect true) ((1 + (4 * payload.length + 2)) + 1) 0
        (indexSlots (frameBits payload ++ rest) (false :: suffix)
          ((earlier.flatMap frameBits).reverse ++ []) []) =
      StackProgram.run (indexSelect true) (1 + (4 * payload.length + 2)) 7
        (indexSlots (frameBits payload ++ rest) suffix ((earlier.flatMap frameBits).reverse ++ []) []) := by
    simp [indexSelect, StackProgram.run, StackProgram.step, StackMachine.branch]
  rw [pop, index_pick_frame payload 1 true]
  simp [indexSelect, StackProgram.run, StackProgram.step]

private theorem frameIndex_delimited_miss (frames : List (List Bool))
    (extra : Nat) (suffix : List Bool) :
    ∃ registers, StackProgram.run (indexSelect true) (3 + skippedFrameCost frames) 0
      (indexSlots (frames.flatMap frameBits)
        (List.replicate (frames.length + extra) true ++ false :: suffix) [] []) =
      some (false, registers) := by
  have name : List.replicate (frames.length + extra) true ++ false :: suffix =
      List.replicate frames.length true ++ (List.replicate extra true ++ false :: suffix) := by
    rw [List.replicate_add, List.append_assoc]
  rw [name, ← List.append_nil (frames.flatMap frameBits), index_skip]
  cases extra <;> simp [indexSelect, StackProgram.run, StackProgram.step, StackMachine.branch,
    List.replicate_succ]

/-- Check one application on the internal type stack. Register 0 contains
the function type, register 1 the argument, and register 2 starts empty.
A matching comparison leaves the codomain and both unconsumed suffixes. -/
def typeApplicationProgram : StackProgram.Program 2 (Fin 13) where
  start := 0
  code q :=
    let table : Vector (StackProgram.Op 2 (Fin 13)) 13 := #v[
      .pop 0 12 12 1, .push 2 true 2, .pop 2 11 12 3,
      .pop 0 12 4 7, .pop 1 12 5 12, .pop 0 12 6 8,
      .pop 1 12 2 12, .pop 1 12 12 9, .pop 1 12 12 5,
      .push 2 true 10, .push 2 true 2, .halt true, .halt false]
    table[q]

private theorem application_same_name (n fuel : Nat) (xs ys pending : List Bool) :
    StackProgram.run typeApplicationProgram (fuel + (2 * n + 2)) 5
      (segmentSlots (List.replicate n true ++ false :: xs)
        (List.replicate n true ++ false :: ys) pending) =
    StackProgram.run typeApplicationProgram fuel 2 (segmentSlots xs ys pending) := by
  induction n with
  | zero => simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch]
  | succ n ih =>
    have time : fuel + (2 * n.succ + 2) = (fuel + (2 * n + 2)) + 2 := by omega
    rw [time]
    simpa [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
      List.replicate_succ] using ih

private theorem application_same_tree (a : TypedSK.Ty) (fuel : Nat)
    (xs ys pending : List Bool) :
    StackProgram.run typeApplicationProgram (fuel + prefixCost a) 2
      (segmentSlots (typePrefix a ++ xs) (typePrefix a ++ ys) (true :: pending)) =
    StackProgram.run typeApplicationProgram fuel 2 (segmentSlots xs ys pending) := by
  induction a generalizing fuel xs ys pending with
  | atom n =>
    have time : fuel + prefixCost (.atom n) = (fuel + (2 * n + 2)) + 3 := by
      simp only [prefixCost]
      omega
    rw [time]
    simpa [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
      typePrefix, List.append_assoc] using application_same_name n fuel xs ys pending
  | arr a b ha hb =>
    have time : fuel + prefixCost (.arr a b) = (fuel + prefixCost b + prefixCost a) + 5 := by
      simp only [prefixCost]
      omega
    rw [time]
    have openArrow :
        StackProgram.run typeApplicationProgram (((fuel + prefixCost b) + prefixCost a) + 5) 2
          (segmentSlots (typePrefix (.arr a b) ++ xs) (typePrefix (.arr a b) ++ ys)
            (true :: pending)) =
        StackProgram.run typeApplicationProgram ((fuel + prefixCost b) + prefixCost a) 2
          (segmentSlots (typePrefix a ++ (typePrefix b ++ xs))
            (typePrefix a ++ (typePrefix b ++ ys)) (true :: true :: pending)) := by
      simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
        typePrefix, List.append_assoc]
    rw [openArrow, ha, hb]

private theorem application_distinct_name (n m extra : Nat) (xs ys pending : List Bool)
    (different : n ≠ m) :
    (StackProgram.run typeApplicationProgram ((2 * n + 3) + extra) 5
      (segmentSlots (List.replicate n true ++ false :: xs)
        (List.replicate m true ++ false :: ys) pending)).map Prod.fst = some false := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact (different rfl).elim
    | succ m =>
      have time : (2 * 0 + 3) + extra = extra + 3 := by omega
      rw [time]
      simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
        List.replicate_succ]
  | succ n ih =>
    cases m with
    | zero =>
      have time : (2 * n.succ + 3) + extra = (2 * n + extra + 2) + 3 := by omega
      rw [time]
      simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
        List.replicate_succ]
    | succ m =>
      have time : (2 * n.succ + 3) + extra = ((2 * n + 3) + extra) + 2 := by omega
      rw [time]
      simpa [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
        List.replicate_succ] using ih m (fun h => different (congrArg Nat.succ h))

private theorem application_distinct_tree (a b : TypedSK.Ty) (extra : Nat)
    (xs ys pending : List Bool) (different : a ≠ b) :
    (StackProgram.run typeApplicationProgram ((prefixCost a + 1) + extra) 2
      (segmentSlots (typePrefix a ++ xs) (typePrefix b ++ ys)
        (true :: pending))).map Prod.fst = some false := by
  induction a generalizing b extra xs ys pending with
  | atom n =>
    cases b with
    | atom m =>
      have time : (prefixCost (.atom n) + 1) + extra = ((2 * n + 3) + extra) + 3 := by
        simp only [prefixCost]
        omega
      rw [time]
      simpa [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
        typePrefix, List.append_assoc] using
        application_distinct_name n m extra xs ys pending
          (fun h => different (congrArg TypedSK.Ty.atom h))
    | arr b c =>
      have time : (prefixCost (.atom n) + 1) + extra = (2 * n + extra + 2) + 4 := by
        simp only [prefixCost]
        omega
      rw [time]
      simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
        typePrefix]
  | arr a c ha hc =>
    cases b with
    | atom n =>
      have time : (prefixCost (.arr a c) + 1) + extra =
          (prefixCost a + prefixCost c + extra + 2) + 4 := by
        simp only [prefixCost]
        omega
      rw [time]
      simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
        typePrefix]
    | arr b d =>
      let fuel := (prefixCost a + 1) + (prefixCost c + extra)
      have time : (prefixCost (.arr a c) + 1) + extra = fuel + 5 := by
        simp only [fuel, prefixCost]
        omega
      rw [time]
      have openArrow :
          StackProgram.run typeApplicationProgram (fuel + 5) 2
            (segmentSlots (typePrefix (.arr a c) ++ xs) (typePrefix (.arr b d) ++ ys)
              (true :: pending)) =
          StackProgram.run typeApplicationProgram fuel 2
            (segmentSlots (typePrefix a ++ (typePrefix c ++ xs))
              (typePrefix b ++ (typePrefix d ++ ys)) (true :: true :: pending)) := by
        simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
          typePrefix, List.append_assoc]
      rw [openArrow]
      by_cases same : a = b
      · subst b
        have allocate : fuel = ((prefixCost c + 1) + extra) + prefixCost a := by
          unfold fuel
          omega
        rw [allocate, application_same_tree]
        exact hc d extra xs ys pending (fun h => different (congrArg (TypedSK.Ty.arr a) h))
      · exact ha b (prefixCost c + extra) (typePrefix c ++ xs) (typePrefix d ++ ys)
          (true :: pending) same

/-- On complete internal types, the finite application program halts and
reports whether the domain equals the argument. Success preserves the entire
codomain, the suffixes of both inputs, and the empty temporary register. -/
theorem typeApplication_arrow (domain codomain argument : TypedSK.Ty) (xs ys : List Bool) :
    let fuel := prefixCost domain + 4
    let result := StackProgram.run typeApplicationProgram fuel typeApplicationProgram.start
      (segmentSlots (typePrefix (.arr domain codomain) ++ xs) (typePrefix argument ++ ys) [])
    result.map Prod.fst = some (decide (domain = argument)) ∧
      (domain = argument →
        result = some (true, segmentSlots (typePrefix codomain ++ xs) ys [])) := by
  dsimp only
  have time : prefixCost domain + 4 = (prefixCost domain + 2) + 2 := by omega
  rw [time]
  have enter :
      StackProgram.run typeApplicationProgram ((prefixCost domain + 2) + 2)
        typeApplicationProgram.start
        (segmentSlots (typePrefix (.arr domain codomain) ++ xs) (typePrefix argument ++ ys) []) =
      StackProgram.run typeApplicationProgram (prefixCost domain + 2) 2
        (segmentSlots (typePrefix domain ++ (typePrefix codomain ++ xs))
          (typePrefix argument ++ ys) [true]) := by
    simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
      typePrefix, List.append_assoc]
  rw [enter]
  by_cases same : domain = argument
  · subst argument
    rw [Nat.add_comm (prefixCost domain) 2, application_same_tree]
    simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch]
  · have fail := application_distinct_tree domain argument 1 (typePrefix codomain ++ xs) ys [] same
    have fuel : (prefixCost domain + 1) + 1 = prefixCost domain + 2 := by omega
    rw [fuel] at fail
    exact ⟨by simpa [same] using fail, fun h => (same h).elim⟩

/-- A complete atomic type in the function slot is rejected at once. -/
theorem typeApplication_atom (name : Nat) (xs argument : List Bool) :
    (StackProgram.run typeApplicationProgram 2 typeApplicationProgram.start
      (segmentSlots (typePrefix (.atom name) ++ xs) argument [])).map Prod.fst = some false := by
  simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch, typePrefix]

def arrowSlots (stack right left pending : List Bool) : StackMachine.Registers 3 :=
  fun r => if r = 0 then stack else if r = 1 then right else if r = 2 then left else pending

private def rightSplitSlot : Fin 3 → Fin 4 := ![0, 1, 3]
private def leftSplitSlot : Fin 3 → Fin 4 := ![0, 2, 3]

private def pushArrow {k : Nat} (dst : Fin (k + 1)) : StackProgram.Program k Bool where
  start := false
  code q := if q then .halt true else .push dst true true

private theorem pushArrow_exec {k : Nat} (dst : Fin (k + 1)) (r : StackMachine.Registers k) :
    StackProgram.Exec (pushArrow dst) false r 2
      (true, StackMachine.set r dst (true :: r dst)) :=
  .next rfl (.halt rfl)

/-- The postfix arrow instruction consumes two whole internal types from the
stack and puts their prefix encoding in function order. The three scratch
registers end empty. -/
def typeArrowProgram : StackProgram.Program 3 (Fin 12 ⊕ (Fin 12 ⊕ (Fin 4 ⊕ (Fin 4 ⊕ Bool)))) :=
  StackProgram.seq (StackFrame.lift rightSplitSlot typeSegmentProgram)
    (StackProgram.seq (StackFrame.lift leftSplitSlot typeSegmentProgram)
      (StackProgram.seq (StackWords.transfer 1 0)
        (StackProgram.seq (StackWords.transfer 2 0) (pushArrow 0))))

private theorem right_split_exec (b : TypedSK.Ty) (stack left : List Bool) :
    ∃ steps, steps ≤ (2 + prefixCost b) + 1 ∧
      StackProgram.Exec (StackFrame.lift rightSplitSlot typeSegmentProgram) typeSegmentProgram.start
        (arrowSlots (typePrefix b ++ stack) [] left []) steps
        (true, arrowSlots stack (typePrefix b).reverse left []) := by
  obtain ⟨steps, bound, verified⟩ := StackProgram.run_exists_exec _ _ _ _ _ (typeSegment_run b stack [])
  have injective : Function.Injective rightSplitSlot := by
    change ∀ x y : Fin 3, rightSplitSlot x = rightSplitSlot y → x = y
    decide +kernel
  have input : StackFrame.pull rightSplitSlot (arrowSlots (typePrefix b ++ stack) [] left []) =
      segmentSlots (typePrefix b ++ stack) [] [] := by
    funext r
    fin_cases r <;> rfl
  obtain ⟨out, executed, projection, retained⟩ := StackFrame.exec_lift rightSplitSlot injective
    typeSegmentProgram verified _ input
  have unchanged : out 2 = left := retained 2 (by intro r; fin_cases r <;> decide)
  have at0 := congrFun projection (0 : Fin 3)
  have at1 := congrFun projection (1 : Fin 3)
  have at3 := congrFun projection (2 : Fin 3)
  change out 1 = (typePrefix b).reverse ++ [] at at1
  rw [List.append_nil] at at1
  have exactOut : out = arrowSlots stack (typePrefix b).reverse left [] := by
    funext r
    fin_cases r
    · exact at0
    · exact at1
    · exact unchanged
    · exact at3
  exact ⟨steps, bound, exactOut ▸ executed⟩

private theorem left_split_exec (a : TypedSK.Ty) (stack right : List Bool) :
    ∃ steps, steps ≤ (2 + prefixCost a) + 1 ∧
      StackProgram.Exec (StackFrame.lift leftSplitSlot typeSegmentProgram) typeSegmentProgram.start
        (arrowSlots (typePrefix a ++ stack) right [] []) steps
        (true, arrowSlots stack right (typePrefix a).reverse []) := by
  obtain ⟨steps, bound, verified⟩ := StackProgram.run_exists_exec _ _ _ _ _ (typeSegment_run a stack [])
  have injective : Function.Injective leftSplitSlot := by
    change ∀ x y : Fin 3, leftSplitSlot x = leftSplitSlot y → x = y
    decide +kernel
  have input : StackFrame.pull leftSplitSlot (arrowSlots (typePrefix a ++ stack) right [] []) =
      segmentSlots (typePrefix a ++ stack) [] [] := by
    funext r
    fin_cases r <;> rfl
  obtain ⟨out, executed, projection, retained⟩ := StackFrame.exec_lift leftSplitSlot injective
    typeSegmentProgram verified _ input
  have unchanged : out 1 = right := retained 1 (by intro r; fin_cases r <;> decide)
  have at0 := congrFun projection (0 : Fin 3)
  have at2 := congrFun projection (1 : Fin 3)
  have at3 := congrFun projection (2 : Fin 3)
  change out 2 = (typePrefix a).reverse ++ [] at at2
  rw [List.append_nil] at at2
  have exactOut : out = arrowSlots stack right (typePrefix a).reverse [] := by
    funext r
    fin_cases r
    · exact at0
    · exact unchanged
    · exact at2
    · exact at3
  exact ⟨steps, bound, exactOut ▸ executed⟩

/-- The fixed postfix instruction preserves the stack suffix and implements
the full arrow constructor, with a bound in the two input types' lengths. -/
theorem typeArrow_exec (a b : TypedSK.Ty) (stack : List Bool) :
    ∃ steps, steps ≤ prefixCost a + prefixCost b +
      2 * ((typePrefix a).length + (typePrefix b).length) + 12 ∧
      StackProgram.Exec typeArrowProgram typeArrowProgram.start
        (arrowSlots (typePrefix b ++ (typePrefix a ++ stack)) [] [] []) steps
        (true, arrowSlots (typePrefix (.arr a b) ++ stack) [] [] []) := by
  obtain ⟨nr, br, hr⟩ := right_split_exec b (typePrefix a ++ stack) []
  obtain ⟨nl, bl, hl⟩ := left_split_exec a stack (typePrefix b).reverse
  let upper := arrowSlots stack (typePrefix b).reverse (typePrefix a).reverse []
  let lower := arrowSlots (typePrefix b ++ stack) [] (typePrefix a).reverse []
  let both := arrowSlots (typePrefix a ++ (typePrefix b ++ stack)) [] [] []
  have rightBack : StackProgram.Exec (StackWords.transfer (k := 3) 1 0) 0 upper
      (2 * (typePrefix b).length + 2) (true, lower) := by
    have h := StackWords.exec_transfer 1 0 (by decide) upper
    have output : StackMachine.set (StackMachine.set upper 1 []) 0 ((upper 1).reverse ++ upper 0) =
        lower := by
      funext r
      fin_cases r <;> simp [upper, lower, arrowSlots, StackMachine.set]
    rw [output] at h
    simpa [upper, arrowSlots] using h
  have leftBack : StackProgram.Exec (StackWords.transfer (k := 3) 2 0) 0 lower
      (2 * (typePrefix a).length + 2) (true, both) := by
    have h := StackWords.exec_transfer 2 0 (by decide) lower
    have output : StackMachine.set (StackMachine.set lower 2 []) 0 ((lower 2).reverse ++ lower 0) =
        both := by
      funext r
      fin_cases r <;> simp [lower, both, arrowSlots, StackMachine.set]
    rw [output] at h
    simpa [lower, arrowSlots] using h
  have finish : StackProgram.Exec (pushArrow 0) false both 2
      (true, arrowSlots (typePrefix (.arr a b) ++ stack) [] [] []) := by
    have output : StackMachine.set both 0 (true :: both 0) =
        arrowSlots (typePrefix (.arr a b) ++ stack) [] [] [] := by
      funext r
      fin_cases r <;>
        simp [both, arrowSlots, StackMachine.set, typePrefix, List.append_assoc]
    rw [← output]
    exact pushArrow_exec 0 both
  have all := StackProgram.exec_seq _ _ hr (StackProgram.exec_seq _ _ hl
    (StackProgram.exec_seq _ _ rightBack (StackProgram.exec_seq _ _ leftBack finish)))
  exact ⟨nr + (nl + ((2 * (typePrefix b).length + 2) +
    ((2 * (typePrefix a).length + 2) + 2))), by omega, all⟩

private def appendAnnotation {k : Nat} (src dst scratch : Fin (k + 1)) :
    StackProgram.Program k (Fin 4 ⊕ Fin 6) :=
  StackProgram.seq (StackWords.transfer src scratch) (StackWords.scatter scratch src dst false true)

private theorem appendAnnotation_exec {k : Nat} (src dst scratch : Fin (k + 1))
    (srcDst : src ≠ dst) (srcTemp : src ≠ scratch) (dstTemp : dst ≠ scratch)
    (r : StackMachine.Registers k) (empty : r scratch = []) :
    StackProgram.Exec (appendAnnotation src dst scratch) (.inl 0) r
      (5 * (r src).length + 4) (true, StackMachine.set r dst (r src ++ r dst)) := by
  let step := StackMachine.set (StackMachine.set r src []) scratch ((r src).reverse ++ r scratch)
  have transfer := StackWords.exec_transfer src scratch srcTemp r
  have scatter := StackWords.exec_scatter scratch src dst (Ne.symm srcTemp) (Ne.symm dstTemp)
    srcDst false true step
  let output := StackMachine.set (StackMachine.set (StackMachine.set step scratch []) src
    ((step scratch).reverse ++ step src)) dst
    ((step scratch).reverse.map (StackWords.mapBit false true) ++ step dst)
  have identity (word : List Bool) : word.map (StackWords.mapBit false true) = word := by
    induction word with
    | nil => rfl
    | cons bit rest ih => simp only [List.map_cons, StackWords.mapBit_identity, ih]
  have restore : output = StackMachine.set r dst (r src ++ r dst) := by
    funext a
    by_cases onTarget : a = dst
    · subst a
      simp [output, step, empty, dstTemp, Ne.symm srcDst, identity]
    · by_cases onSource : a = src
      · subst a
        simp [output, step, empty, srcTemp, srcDst]
      · by_cases onTemp : a = scratch
        · subst a
          simp [output, step, StackMachine.set, empty, Ne.symm dstTemp, Ne.symm srcTemp]
        · simp [output, step, StackMachine.set, onTarget, onSource, onTemp]
  have time : (2 * (r src).length + 2) + (3 * (step scratch).length + 2) =
      5 * (r src).length + 4 := by
    simp [step, empty]
    omega
  have both := StackProgram.exec_seq _ _ transfer scatter
  change StackProgram.Exec (appendAnnotation src dst scratch) (.inl 0) r
    ((2 * (r src).length + 2) + (3 * (step scratch).length + 2)) (true, output) at both
  rw [time, restore] at both
  exact both

private abbrev AnnotationControl := Fin 4 ⊕ Fin 6
private abbrev KControl := AnnotationControl ⊕ (AnnotationControl ⊕ (Bool ⊕ (AnnotationControl ⊕ Bool)))

/-- The K instruction constructs the complete annotated type from the two
unbounded annotation frames. Registers 1 and 2 retain their values. -/
def typeKProgram : StackProgram.Program 3 KControl :=
  StackProgram.seq (appendAnnotation 1 0 3) (StackProgram.seq (appendAnnotation 2 0 3)
    (StackProgram.seq (pushArrow 0) (StackProgram.seq (appendAnnotation 1 0 3) (pushArrow 0))))

private theorem k_put (stack a b word : List Bool) :
    StackMachine.set (arrowSlots stack a b []) 0 word = arrowSlots word a b [] := by
  funext r
  fin_cases r <;> rfl

private theorem k_copy_a (stack a b : List Bool) :
    StackProgram.Exec (appendAnnotation (k := 3) 1 0 3) (.inl 0) (arrowSlots stack a b [])
      (5 * a.length + 4) (true, arrowSlots (a ++ stack) a b []) := by
  have exec := appendAnnotation_exec (k := 3) 1 0 3 (by decide) (by decide) (by decide)
    (arrowSlots stack a b []) rfl
  exact k_put stack a b (a ++ stack) ▸ exec

private theorem k_copy_b (stack a b : List Bool) :
    StackProgram.Exec (appendAnnotation (k := 3) 2 0 3) (.inl 0) (arrowSlots stack a b [])
      (5 * b.length + 4) (true, arrowSlots (b ++ stack) a b []) := by
  have exec := appendAnnotation_exec (k := 3) 2 0 3 (by decide) (by decide) (by decide)
    (arrowSlots stack a b []) rfl
  exact k_put stack a b (b ++ stack) ▸ exec

private theorem k_push (stack a b : List Bool) :
    StackProgram.Exec (pushArrow (k := 3) 0) false (arrowSlots stack a b []) 2
      (true, arrowSlots (true :: stack) a b []) := by
  exact k_put stack a b (true :: stack) ▸ pushArrow_exec 0 (arrowSlots stack a b [])

/-- This real K instruction appends its instantiated type to the type stack.
Its exact time is linear in the complete annotations. -/
theorem typeK_exec (a b : TypedSK.Ty) (stack : List Bool) :
    StackProgram.Exec typeKProgram typeKProgram.start
      (arrowSlots stack (typePrefix a) (typePrefix b) [])
      (10 * (typePrefix a).length + 5 * (typePrefix b).length + 16)
      (true, arrowSlots (typePrefix (.arr a (.arr b a)) ++ stack) (typePrefix a) (typePrefix b) []) := by
  let x := typePrefix a
  let y := typePrefix b
  have a1 := k_copy_a stack x y
  have b1 := k_copy_b (x ++ stack) x y
  have middle := k_push (y ++ (x ++ stack)) x y
  have a2 := k_copy_a (true :: (y ++ (x ++ stack))) x y
  have outer := k_push (x ++ (true :: (y ++ (x ++ stack)))) x y
  have exec := StackProgram.exec_seq _ _ a1 (StackProgram.exec_seq _ _ b1
    (StackProgram.exec_seq _ _ middle (StackProgram.exec_seq _ _ a2 outer)))
  have time : (5 * x.length + 4) + ((5 * y.length + 4) + (2 + ((5 * x.length + 4) + 2))) =
      10 * x.length + 5 * y.length + 16 := by omega
  rw [time] at exec
  change StackProgram.Exec typeKProgram typeKProgram.start _ _ _ at exec
  simpa only [x, y, typePrefix, List.cons_append, List.append_assoc] using exec

private abbrev SLeftControl := AnnotationControl ⊕ (AnnotationControl ⊕ (Bool ⊕
  (AnnotationControl ⊕ (Bool ⊕ Bool))))
private abbrev SRightControl := AnnotationControl ⊕ (AnnotationControl ⊕ (Bool ⊕
  (AnnotationControl ⊕ (AnnotationControl ⊕ (Bool ⊕ Bool)))))
private abbrev SControl := SRightControl ⊕ SLeftControl

private def sRight : StackProgram.Program 4 SRightControl :=
  StackProgram.seq (appendAnnotation 3 0 4) (StackProgram.seq (appendAnnotation 1 0 4)
    (StackProgram.seq (pushArrow 0) (StackProgram.seq (appendAnnotation 2 0 4)
      (StackProgram.seq (appendAnnotation 1 0 4) (StackProgram.seq (pushArrow 0) (pushArrow 0))))))

private def sLeft : StackProgram.Program 4 SLeftControl :=
  StackProgram.seq (appendAnnotation 3 0 4) (StackProgram.seq (appendAnnotation 2 0 4)
    (StackProgram.seq (pushArrow 0) (StackProgram.seq (appendAnnotation 1 0 4)
      (StackProgram.seq (pushArrow 0) (pushArrow 0)))))

/-- Prepare the instantiated S type from three complete annotations. Each
repeated annotation is physically copied, in reverse construction order. -/
def typeSProgram : StackProgram.Program 4 SControl :=
  StackProgram.seq sRight sLeft

private def sSlots (stack a b c : List Bool) : StackMachine.Registers 4 :=
  fun r => if r = 0 then stack else if r = 1 then a else if r = 2 then b else if r = 3 then c else []

private theorem s_put (stack a b c word : List Bool) :
    StackMachine.set (sSlots stack a b c) 0 word = sSlots word a b c := by
  funext r
  fin_cases r <;> rfl

private theorem s_copy (slot : Fin 5) (fits : slot.val < 4) (nonzero : slot ≠ 0)
    (stack a b c : List Bool) :
    let r := sSlots stack a b c
    StackProgram.Exec (appendAnnotation slot 0 4) (.inl 0) r
      (5 * (r slot).length + 4) (true, sSlots (r slot ++ stack) a b c) := by
  dsimp only
  have distinct : slot ≠ (4 : Fin 5) := by
    intro eq
    subst slot
    omega
  have exec := appendAnnotation_exec slot 0 4 nonzero distinct (by decide) (sSlots stack a b c) rfl
  exact s_put stack a b c ((sSlots stack a b c) slot ++ stack) ▸ exec

private theorem s_push (stack a b c : List Bool) :
    StackProgram.Exec (pushArrow (k := 4) 0) false (sSlots stack a b c) 2
      (true, sSlots (true :: stack) a b c) := by
  exact s_put stack a b c (true :: stack) ▸ pushArrow_exec 0 (sSlots stack a b c)

/-- The S type uses three copies of its first annotation and two copies
of each of the other two. The exact time includes all six arrow tags. -/
theorem typeS_exec (a b c : TypedSK.Ty) (stack : List Bool) :
    StackProgram.Exec typeSProgram typeSProgram.start
      (sSlots stack (typePrefix a) (typePrefix b) (typePrefix c))
      (15 * (typePrefix a).length + 10 * ((typePrefix b).length + (typePrefix c).length) + 40)
      (true, sSlots (typePrefix (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))) ++ stack)
        (typePrefix a) (typePrefix b) (typePrefix c)) := by
  let x := typePrefix a
  let y := typePrefix b
  let z := typePrefix c
  let argumentResult := true :: (x ++ (z ++ stack))
  let functionArgument := true :: (x ++ (y ++ argumentResult))
  let right := true :: functionArgument
  let leftResult := true :: (y ++ (z ++ right))
  let left := true :: (x ++ leftResult)
  have innerRight := StackProgram.exec_seq _ _ (s_copy 3 (by decide) (by decide) stack x y z)
    (StackProgram.exec_seq _ _ (s_copy 1 (by decide) (by decide) (z ++ stack) x y z)
      (StackProgram.exec_seq _ _ (s_push (x ++ (z ++ stack)) x y z)
        (StackProgram.exec_seq _ _ (s_copy 2 (by decide) (by decide) argumentResult x y z)
          (StackProgram.exec_seq _ _ (s_copy 1 (by decide) (by decide) (y ++ argumentResult) x y z)
            (StackProgram.exec_seq _ _ (s_push (x ++ (y ++ argumentResult)) x y z)
              (s_push functionArgument x y z))))))
  have rest := StackProgram.exec_seq _ _ (s_copy 3 (by decide) (by decide) right x y z)
    (StackProgram.exec_seq _ _ (s_copy 2 (by decide) (by decide) (z ++ right) x y z)
      (StackProgram.exec_seq _ _ (s_push (y ++ (z ++ right)) x y z)
        (StackProgram.exec_seq _ _ (s_copy 1 (by decide) (by decide) leftResult x y z)
          (StackProgram.exec_seq _ _ (s_push (x ++ leftResult) x y z)
            (s_push left x y z)))))
  have execution := StackProgram.exec_seq sRight sLeft innerRight rest
  let rightTime := (5 * z.length + 4) + ((5 * x.length + 4) +
    (2 + ((5 * y.length + 4) + ((5 * x.length + 4) + (2 + 2)))))
  let leftTime := (5 * z.length + 4) + ((5 * y.length + 4) + (2 + ((5 * x.length + 4) + (2 + 2))))
  change StackProgram.Exec typeSProgram typeSProgram.start (sSlots stack x y z)
    (rightTime + leftTime) (true, sSlots (true :: left) x y z) at execution
  have time : rightTime + leftTime = 15 * x.length + 10 * (y.length + z.length) + 40 := by
    dsimp only [leftTime, rightTime]
    omega
  rw [time] at execution
  simpa only [left, leftResult, right, functionArgument, argumentResult, x, y, z,
    typePrefix, List.cons_append, List.append_assoc] using execution

private abbrev ApplicationControl := Fin 12 ⊕ (Fin 4 ⊕ Fin 13)

private def splitArgumentSlot : Fin 3 → Fin 4 := ![0, 3, 2]
private def checkArgumentSlot : Fin 3 → Fin 4 := ![0, 1, 2]

/-- Apply the finite comparison to the two top words of a real concatenated
type stack. The first phase removes one complete argument from register 0. -/
def typeStackApply : StackProgram.Program 3 ApplicationControl :=
  StackProgram.seq (StackFrame.lift splitArgumentSlot typeSegmentProgram)
    (StackProgram.seq (StackWords.transfer 3 1)
      (StackFrame.lift checkArgumentSlot typeApplicationProgram))

private theorem split_argument_exec (arg : TypedSK.Ty) (stack : List Bool) :
    ∃ steps, steps ≤ prefixCost arg + 3 ∧
      StackProgram.Exec (StackFrame.lift splitArgumentSlot typeSegmentProgram) typeSegmentProgram.start
        (arrowSlots (typePrefix arg ++ stack) [] [] []) steps
        (true, arrowSlots stack [] [] (typePrefix arg).reverse) := by
  obtain ⟨steps, bound, verified⟩ := StackProgram.run_exists_exec _ _ _ _ _ (typeSegment_run arg stack [])
  have injective : Function.Injective splitArgumentSlot := by
    change ∀ x y : Fin 3, splitArgumentSlot x = splitArgumentSlot y → x = y
    decide +kernel
  have input : StackFrame.pull splitArgumentSlot (arrowSlots (typePrefix arg ++ stack) [] [] []) =
      segmentSlots (typePrefix arg ++ stack) [] [] := by
    funext r
    fin_cases r <;> rfl
  obtain ⟨out, executed, projection, retained⟩ := StackFrame.exec_lift splitArgumentSlot injective
    typeSegmentProgram verified _ input
  have at0 := congrFun projection (0 : Fin 3)
  have at3 := congrFun projection (1 : Fin 3)
  have at2 := congrFun projection (2 : Fin 3)
  have at1 := retained 1 (by intro r; fin_cases r <;> decide)
  change out 3 = (typePrefix arg).reverse ++ [] at at3
  rw [List.append_nil] at at3
  have exactOut : out = arrowSlots stack [] [] (typePrefix arg).reverse := by
    funext r
    fin_cases r
    · exact at0
    · exact at1
    · exact at2
    · exact at3
  exact ⟨steps, by omega, exactOut ▸ executed⟩

private theorem transferArgument (argument : TypedSK.Ty) (stack : List Bool) :
    StackProgram.Exec (StackWords.transfer 3 1) 0
      (arrowSlots stack [] [] (typePrefix argument).reverse)
      (2 * (typePrefix argument).length + 2)
      (true, arrowSlots stack (typePrefix argument) [] []) := by
  let middle := arrowSlots stack [] [] (typePrefix argument).reverse
  have put := StackWords.exec_transfer 3 1 (by decide) middle
  have out : StackMachine.set (StackMachine.set middle 3 []) 1 ((middle 3).reverse ++ middle 1) =
      arrowSlots stack (typePrefix argument) [] [] := by
    funext r
    fin_cases r <;> simp [middle, arrowSlots, StackMachine.set]
  rw [out] at put
  change StackProgram.Exec (StackWords.transfer 3 1) 0 middle
    (2 * ((typePrefix argument).reverse).length + 2)
    (true, arrowSlots stack (typePrefix argument) [] []) at put
  simpa only [List.length_reverse] using put

private theorem lifted_application (word argument : List Bool)
    (steps : Nat) (decision : Bool) (out : StackMachine.Registers 2)
    (exec : StackProgram.Exec typeApplicationProgram typeApplicationProgram.start
      (segmentSlots word argument []) steps (decision, out)) :
    StackProgram.Exec (StackFrame.lift checkArgumentSlot typeApplicationProgram)
      typeApplicationProgram.start (arrowSlots word argument [] []) steps
      (decision, arrowSlots (out 0) (out 1) (out 2) []) := by
  have injective : Function.Injective checkArgumentSlot := by
    change ∀ x y : Fin 3, checkArgumentSlot x = checkArgumentSlot y → x = y
    decide +kernel
  have input : StackFrame.pull checkArgumentSlot (arrowSlots word argument [] []) =
      segmentSlots word argument [] := by
    funext r
    fin_cases r <;> rfl
  obtain ⟨result, running, projection, retained⟩ := StackFrame.exec_lift checkArgumentSlot injective
    typeApplicationProgram exec _ input
  have at0 := congrFun projection (0 : Fin 3)
  have at1 := congrFun projection (1 : Fin 3)
  have at2 := congrFun projection (2 : Fin 3)
  have at3 := retained 3 (by intro r; fin_cases r <;> decide)
  have exactOut : result = arrowSlots (out 0) (out 1) (out 2) [] := by
    funext r
    fin_cases r
    · exact at0
    · exact at1
    · exact at2
    · exact at3
  exact exactOut ▸ running

/-- The application instruction consumes the top two types of the actual
stack. Success replaces them by the codomain and preserves every older bit.
An unequal domain produces a counted rejection. -/
theorem typeStackApply_arrow (argument domain codomain : TypedSK.Ty) (stack : List Bool) :
    ∃ steps out, steps ≤ prefixCost argument + prefixCost domain +
          2 * (typePrefix argument).length + 9 ∧
      StackProgram.Exec typeStackApply typeStackApply.start
        (arrowSlots (typePrefix argument ++ (typePrefix (.arr domain codomain) ++ stack)) [] [] [])
        steps (decide (domain = argument), out) ∧
      (domain = argument → out = arrowSlots (typePrefix codomain ++ stack) [] [] []) := by
  let fn := typePrefix (.arr domain codomain) ++ stack
  let arg := typePrefix argument
  obtain ⟨splitTime, splitBound, split⟩ := split_argument_exec argument fn
  have transfer := transferArgument argument fn
  let fuel := prefixCost domain + 4
  let result := StackProgram.run typeApplicationProgram fuel typeApplicationProgram.start
    (segmentSlots fn arg [])
  have compared : result.map Prod.fst = some (decide (domain = argument)) ∧
      (domain = argument → result = some (true, segmentSlots (typePrefix codomain ++ stack) [] [])) := by
    simpa only [result, fuel, fn, arg, List.append_nil] using
      typeApplication_arrow domain codomain argument stack []
  cases run : result with
  | none => simp [run] at compared
  | some answer =>
    obtain ⟨decision, registers⟩ := answer
    have decisionEq : decision = decide (domain = argument) := by
      simpa only [run, Option.map_some, Option.some.injEq] using compared.1
    obtain ⟨applyTime, bounded, applied⟩ := StackProgram.run_exists_exec _ _ _ _ _ run
    have comparedExec := lifted_application fn arg _ _ _ applied
    have linked := StackProgram.exec_seq _ _ split (StackProgram.exec_seq _ _ transfer comparedExec)
    change StackProgram.Exec typeStackApply typeStackApply.start _ _ _ at linked
    rw [decisionEq] at linked
    refine ⟨splitTime + (2 * (typePrefix argument).length + 2 + applyTime), _,
      by dsimp only [fuel] at bounded; omega, linked, ?_⟩
    intro same
    have observed := compared.2 same
    rw [run] at observed
    have output : registers = segmentSlots (typePrefix codomain ++ stack) [] [] :=
      congrArg Prod.snd (Option.some.inj observed)
    rw [output] <;> rfl

/-- An application whose function stack item is atomic reaches the literal
rejecting halt after reading the argument and the function head. -/
theorem typeStackApply_atom (argument : TypedSK.Ty) (name : Nat) (stack : List Bool) :
    ∃ steps out, steps ≤ prefixCost argument + 2 * (typePrefix argument).length + 7 ∧
      StackProgram.Exec typeStackApply typeStackApply.start
        (arrowSlots (typePrefix argument ++ (typePrefix (.atom name) ++ stack)) [] [] [])
        steps (false, out) := by
  let fn := typePrefix (.atom name) ++ stack
  obtain ⟨splitTime, splitBound, split⟩ := split_argument_exec argument fn
  have transfer := transferArgument argument fn
  let result := StackProgram.run typeApplicationProgram 2 typeApplicationProgram.start
    (segmentSlots fn (typePrefix argument) [])
  have observed : result.map Prod.fst = some false := typeApplication_atom name stack (typePrefix argument)
  cases run : result with
  | none => simp [run] at observed
  | some answer =>
    obtain ⟨decision, registers⟩ := answer
    have no : decision = false := by simpa only [run, Option.map_some, Option.some.injEq] using observed
    obtain ⟨count, enough, exec⟩ := StackProgram.run_exists_exec _ _ _ _ _ run
    have comparedExec := lifted_application fn (typePrefix argument) _ decision registers exec
    have linked := StackProgram.exec_seq _ _ split (StackProgram.exec_seq _ _ transfer comparedExec)
    change StackProgram.Exec typeStackApply typeStackApply.start _ _ _ at linked
    rw [no] at linked
    exact ⟨splitTime + (2 * (typePrefix argument).length + 2 + count), _, by omega, linked⟩

section TypeResult

open TypedSKCodec (Token encodeResult putToken putTokens tyTokens)

private def emitPostfix : StackProgram.Program 2 (Fin 16) where
  start := 0
  code q :=
    let instructions : Vector (StackProgram.Op 2 (Fin 16)) 16 := #v[
      .pop 0 14 1 8,
      .push 1 false 2, .push 1 false 3, .push 1 false 4,
      .pop 0 14 6 5, .push 1 true 4, .push 1 false 7,
      .pop 2 13 9 10, .push 2 false 0, .push 2 true 0,
      .push 1 false 11, .push 1 false 12, .push 1 true 7,
      .peek 0 15 14 14, .halt false, .halt true]
    instructions[q]

/-- Bound the postfix emitter by the type constructors and their unary payloads. -/
def emitTime : TypedSK.Ty → Nat
  | .atom n => 2 * n + 6
  | .arr a b => emitTime a + emitTime b + 8

private theorem packet_append (token : Token) (tail : List Bool) :
    putToken token tail = putToken token [] ++ tail := by
  have payload (n : Nat) (xs ys : List Bool) :
      putToken (.atom n) (xs ++ ys) = putToken (.atom n) xs ++ ys := by
    induction n generalizing xs ys with
    | zero => rfl
    | succ n ih =>
      have same := congrArg (fun word : List Bool => word.drop 3) (ih xs ys)
      exact congrArg (fun word : List Bool => false :: false :: false :: true :: word) same
  cases token with
  | atom n => exact payload n [] tail
  | var n =>
    have same := congrArg (fun word : List Bool => word.drop 3) (payload n [] tail)
    exact congrArg (fun word : List Bool => false :: true :: false :: word) same
  | arrow | k | s | app | emptyContext | addAssumption => rfl

private theorem packets_append (left right : List Token) :
    putTokens (left ++ right) = putTokens left ++ putTokens right := by
  induction left with
  | nil => rfl
  | cons token left ih =>
    simp only [List.cons_append, putTokens, ih]
    rw [packet_append token (putTokens left ++ putTokens right),
      packet_append token (putTokens left), List.append_assoc]

private theorem atom_packet (n : Nat) :
    putTokens (tyTokens (.atom n)) =
      false :: false :: false :: (List.replicate n true ++ [false]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have suffix := congrArg (fun word : List Bool => word.drop 3) ih
    rw [List.replicate_succ, List.cons_append]
    exact congrArg (fun word : List Bool => false :: false :: false :: true :: word) suffix

private theorem emit_unary (n fuel : Nat) (rest saved pending : List Bool) :
    StackProgram.run emitPostfix (fuel + (2 * n + 2)) 4
        (segmentSlots (List.replicate n true ++ false :: rest) saved pending) =
      StackProgram.run emitPostfix fuel 7
        (segmentSlots rest (false :: (List.replicate n true ++ saved)) pending) := by
  induction n generalizing saved with
  | zero =>
    simp [emitPostfix, StackProgram.run, StackProgram.step, StackMachine.branch]
  | succ n ih =>
    have time : fuel + (2 * (n + 1) + 2) = (fuel + (2 * n + 2)) + 2 := by omega
    have input : List.replicate (n + 1) true ++ false :: rest =
        true :: (List.replicate n true ++ false :: rest) := rfl
    have take :
        StackProgram.run emitPostfix ((fuel + (2 * n + 2)) + 2) 4
          (segmentSlots (true :: (List.replicate n true ++ false :: rest)) saved pending) =
        StackProgram.run emitPostfix (fuel + (2 * n + 2)) 4
          (segmentSlots (List.replicate n true ++ false :: rest) (true :: saved) pending) := by
      simp [emitPostfix, StackProgram.run, StackProgram.step, StackMachine.branch]
    have ordered : List.replicate (n + 1) true ++ saved =
        List.replicate n true ++ true :: saved := by
      rw [List.replicate_succ', List.append_assoc] <;> rfl
    rw [time, input, take, ih, ordered]

/-- States 0 and 7 delimit the processing of a single prefix type. State 7
then reads the continuation marker that was saved when its parent opened. -/
private theorem emit_type (ty : TypedSK.Ty) (fuel : Nat) (rest saved pending : List Bool) :
    StackProgram.run emitPostfix (fuel + emitTime ty) 0
        (segmentSlots (typePrefix ty ++ rest) saved pending) =
      StackProgram.run emitPostfix fuel 7
        (segmentSlots rest ((putTokens (tyTokens ty)).reverse ++ saved) pending) := by
  induction ty generalizing fuel rest saved pending with
  | atom n =>
    have time : fuel + emitTime (.atom n) = (fuel + (2 * n + 2)) + 4 := by
      simp only [emitTime]
      omega
    rw [time]
    have start :
        StackProgram.run emitPostfix ((fuel + (2 * n + 2)) + 4) 0
          (segmentSlots (typePrefix (.atom n) ++ rest) saved pending) =
        StackProgram.run emitPostfix (fuel + (2 * n + 2)) 4
          (segmentSlots (List.replicate n true ++ false :: rest)
            (false :: false :: false :: saved) pending) := by
      simp [emitPostfix, StackProgram.run, StackProgram.step, StackMachine.branch,
        typePrefix, List.append_assoc]
    rw [start, emit_unary, atom_packet]
    simp [List.reverse_cons, List.reverse_append, List.append_assoc]
  | arr a b ha hb =>
    let outer := fuel + 4
    let right := outer + emitTime b
    let left := (right + 2) + emitTime a
    let aBits := (putTokens (tyTokens a)).reverse
    let bBits := (putTokens (tyTokens b)).reverse
    have time : fuel + emitTime (.arr a b) = left + 2 := by
      simp only [emitTime, left, right, outer]
      omega
    rw [time]
    have start :
        StackProgram.run emitPostfix (left + 2) 0
          (segmentSlots (typePrefix (.arr a b) ++ rest) saved pending) =
        StackProgram.run emitPostfix left 0
          (segmentSlots (typePrefix a ++ (typePrefix b ++ rest)) saved (false :: pending)) := by
      simp [emitPostfix, StackProgram.run, StackProgram.step, StackMachine.branch,
        typePrefix, List.append_assoc]
    have middle :
        StackProgram.run emitPostfix (right + 2) 7
          (segmentSlots (typePrefix b ++ rest) (aBits ++ saved) (false :: pending)) =
        StackProgram.run emitPostfix right 0
          (segmentSlots (typePrefix b ++ rest) (aBits ++ saved) (true :: pending)) := by
      simp [emitPostfix, StackProgram.run, StackProgram.step, StackMachine.branch]
    have finish :
        StackProgram.run emitPostfix outer 7
          (segmentSlots rest (bBits ++ (aBits ++ saved)) (true :: pending)) =
        StackProgram.run emitPostfix fuel 7
          (segmentSlots rest (true :: false :: false :: (bBits ++ (aBits ++ saved))) pending) := by
      simp [outer, emitPostfix, StackProgram.run, StackProgram.step, StackMachine.branch]
    calc
      _ = StackProgram.run emitPostfix left 0
            (segmentSlots (typePrefix a ++ (typePrefix b ++ rest)) saved (false :: pending)) := start
      _ = StackProgram.run emitPostfix (right + 2) 7
            (segmentSlots (typePrefix b ++ rest) (aBits ++ saved) (false :: pending)) :=
              ha (right + 2) (typePrefix b ++ rest) saved (false :: pending)
      _ = StackProgram.run emitPostfix right 0
            (segmentSlots (typePrefix b ++ rest) (aBits ++ saved) (true :: pending)) := middle
      _ = StackProgram.run emitPostfix outer 7
            (segmentSlots rest (bBits ++ (aBits ++ saved)) (true :: pending)) :=
              hb outer rest (aBits ++ saved) (true :: pending)
      _ = StackProgram.run emitPostfix fuel 7
            (segmentSlots rest (true :: false :: false :: (bBits ++ (aBits ++ saved))) pending) :=
              finish
      _ = _ := by
        simp [tyTokens, packets_append, putTokens, putToken, aBits, bBits,
          List.reverse_append, List.append_assoc]

private def putAccepted : StackProgram.Program 2 Bool where
  start := false
  code done := if done then .halt true else .push 0 true true

/-- Convert an internal prefix type into the canonical accepted result
frame in register zero. The other two registers are left empty. -/
def typeResultProgram : StackProgram.Program 2 (Sum (Fin 16) (Sum (Fin 4) Bool)) :=
  StackProgram.seq emitPostfix (StackProgram.seq (StackWords.transfer 1 0) putAccepted)

theorem typeResult_exec (ty : TypedSK.Ty) :
    ∃ steps, steps ≤ emitTime ty + 2 * (putTokens (tyTokens ty)).length + 7 ∧
      StackProgram.Exec typeResultProgram typeResultProgram.start
        (segmentSlots (typePrefix ty) [] []) steps
        (true, segmentSlots (encodeResult (.accepted ty)) [] []) := by
  let bits := putTokens (tyTokens ty)
  let input := segmentSlots (typePrefix ty) [] []
  let mid := segmentSlots [] bits.reverse []
  let output := segmentSlots bits [] []
  have collected : StackProgram.run emitPostfix (3 + emitTime ty) 0 input =
      some (true, mid) := by
    have run := emit_type ty 3 [] [] []
    simp only [List.append_nil] at run
    exact run.trans (by
      simp [mid, bits, emitPostfix, StackProgram.run, StackProgram.step, StackMachine.branch])
  obtain ⟨n, bound, collect⟩ := StackProgram.run_exists_exec _ _ _ _ _ collected
  have restore : StackProgram.Exec (StackWords.transfer 1 0) 0 mid
      (2 * bits.length + 2) (true, output) := by
    simpa only [mid, output, segment_read_src, segment_read_dst, segment_set_src,
      segment_set_dst, List.length_reverse, List.reverse_reverse, List.append_nil] using
      (StackWords.exec_transfer (k := 2) 1 0 (by decide) mid)
  have status : StackProgram.Exec putAccepted putAccepted.start output 2
      (true, segmentSlots (encodeResult (.accepted ty)) [] []) := by
    apply StackProgram.Exec.next (q' := true)
      (r' := segmentSlots (encodeResult (.accepted ty)) [] [])
    · simp [StackProgram.step, putAccepted, output, bits, encodeResult]
    · apply StackProgram.Exec.halt
      simp [StackProgram.step, putAccepted, encodeResult]
  have linked := StackProgram.exec_seq (StackWords.transfer 1 0) putAccepted restore status
  refine ⟨n + (2 * bits.length + 2 + 2), by dsimp [bits]; omega, ?_⟩
  exact StackProgram.exec_seq emitPostfix _ collect linked

end TypeResult

section ContextFrames

/-- Front of the context register is de Bruijn index zero. Types use the
same prefix representation consumed by application and result emission. -/
def contextBits (types : List TypedSK.Ty) : List Bool :=
  types.flatMap (fun ty => frameBits (typePrefix ty))

private def escaped : List Bool → List Bool
  | [] => []
  | bit :: rest => false :: bit :: escaped rest

private theorem escaped_append (left right : List Bool) :
    escaped (left ++ right) = escaped left ++ escaped right := by
  induction left <;> simp_all [escaped]

private theorem frame_end (bits : List Bool) : frameBits bits = escaped bits ++ [true] := by
  induction bits <;> simp_all [escaped, frameBits]

private def installFrame : StackProgram.Program 2 (Fin 7) where
  start := 0
  code state :=
    let instructions : Vector (StackProgram.Op 2 (Fin 7)) 7 := #v[
      .push 1 true 1, .pop 2 5 2 3, .push 1 false 4, .push 1 true 4,
      .push 1 false 1, .halt true, .halt false]
    instructions[state]

private theorem install_frame_bit (bit : Bool) (fuel : Nat) (saved pending : List Bool) :
    StackProgram.run installFrame (fuel + 3) 1 (segmentSlots [] saved (bit :: pending)) =
      StackProgram.run installFrame fuel 1 (segmentSlots [] (false :: bit :: saved) pending) := by
  cases bit <;> simp [installFrame, StackProgram.run, StackProgram.step, StackMachine.branch]

private theorem install_frame_payload (bits saved : List Bool) :
    StackProgram.run installFrame (3 * bits.length + 2) 1
        (segmentSlots [] saved bits.reverse) =
      some (true, segmentSlots [] (escaped bits ++ saved) []) := by
  induction bits using List.reverseRecOn generalizing saved with
  | nil => simp [installFrame, StackProgram.run, StackProgram.step, StackMachine.branch, escaped]
  | append_singleton bits bit ih =>
    have time : 3 * (bits ++ [bit]).length + 2 = (3 * bits.length + 2) + 3 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    rw [time, List.reverse_append, List.reverse_singleton]
    change StackProgram.run installFrame ((3 * bits.length + 2) + 3) 1
      (segmentSlots [] saved (bit :: bits.reverse)) = _
    rw [install_frame_bit, ih]
    simp [escaped_append, escaped, List.append_assoc]

/-- Install the sole completed type of an assumption as the newest
context frame, consuming that type from the temporary stack. -/
def contextBindProgram : StackProgram.Program 2 (Sum (Fin 4) (Fin 7)) :=
  StackProgram.seq (StackWords.transfer 0 2) installFrame

theorem contextBind_exec (ty : TypedSK.Ty) (Γ : List TypedSK.Ty) :
    ∃ time, time ≤ 5 * (typePrefix ty).length + 5 ∧
      StackProgram.Exec contextBindProgram contextBindProgram.start
        (segmentSlots (typePrefix ty) (contextBits Γ) []) time
        (true, segmentSlots [] (contextBits (ty :: Γ)) []) := by
  let bits := typePrefix ty
  let old := contextBits Γ
  let input := segmentSlots bits old []
  let reversed := segmentSlots [] old bits.reverse
  have transfer : StackProgram.Exec (StackWords.transfer 0 2) 0 input
      (2 * bits.length + 2) (true, reversed) := by
    simpa only [input, reversed, segment_read_src, segment_read_pending, segment_set_src,
      segment_set_pending, List.append_nil] using
      (StackWords.exec_transfer (k := 2) 0 2 (by decide) input)
  have built : StackProgram.run installFrame (3 * bits.length + 3) 0 reversed =
      some (true, segmentSlots [] (frameBits bits ++ old) []) := by
    have start : StackProgram.step installFrame 0 reversed =
        .inr (1, segmentSlots [] (true :: old) bits.reverse) := by
      simp [StackProgram.step, installFrame, reversed]
    change StackProgram.run installFrame ((3 * bits.length + 2) + 1) 0 reversed = _
    rw [StackProgram.run, start]
    change StackProgram.run installFrame (3 * bits.length + 2) 1
      (segmentSlots [] (true :: old) bits.reverse) = _
    rw [install_frame_payload bits (true :: old), frame_end]
    simp only [List.append_assoc, List.singleton_append]
  obtain ⟨time, le, exec⟩ := StackProgram.run_exists_exec _ _ _ _ _ built
  exact ⟨2 * bits.length + 2 + time, by dsimp only [bits] at le ⊢; omega,
    StackProgram.exec_seq _ _ transfer exec⟩

/-- Restore the selected context frame and push its full payload onto the
type stack. Only the saved frame is inspected during reconstruction. -/
private def restoreFound : StackProgram.Program 3 (Fin 13) where
  start := 0
  code state :=
    let instructions : Vector (StackProgram.Op 3 (Fin 13)) 13 := #v[
      .pop 3 12 12 1, .push 0 true 2, .pop 3 11 3 4,
      .pop 3 12 5 12, .pop 3 12 6 12, .push 0 false 7, .push 0 true 8,
      .push 1 false 9, .push 1 true 9, .push 0 false 2,
      .halt false, .halt true, .halt false]
    instructions[state]

private theorem restore_frame_bit (bit : Bool) (fuel : Nat) (context stack saved pending : List Bool) :
    StackProgram.run restoreFound (fuel + 5) 2
      (indexSlots context stack saved (bit :: false :: pending)) =
    StackProgram.run restoreFound fuel 2
      (indexSlots (false :: bit :: context) (bit :: stack) saved pending) := by
  cases bit <;> simp [restoreFound, StackProgram.run, StackProgram.step, StackMachine.branch]

private theorem restore_frame_bits (bits : List Bool) (context stack saved : List Bool) :
    StackProgram.run restoreFound (5 * bits.length + 2) 2
      (indexSlots context stack saved (escaped bits).reverse) =
    some (true, indexSlots
      (escaped bits ++ context) (bits ++ stack) saved []) := by
  induction bits using List.reverseRecOn generalizing context stack with
  | nil => simp [restoreFound, StackProgram.run, StackProgram.step, StackMachine.branch, escaped]
  | append_singleton bits bit ih =>
    have time : 5 * (bits ++ [bit]).length + 2 = (5 * bits.length + 2) + 5 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have packed : (escaped (bits ++ [bit])).reverse = bit :: false :: (escaped bits).reverse := by
      rw [escaped_append, List.reverse_append]
      rfl
    rw [time, packed, restore_frame_bit, ih]
    simp [escaped_append, escaped, List.append_assoc]

private theorem restore_found (bits rest stack saved : List Bool) :
    StackProgram.run restoreFound (5 * bits.length + 4) restoreFound.start
        (indexSlots rest stack saved (frameBits bits).reverse) =
      some (true, indexSlots (frameBits bits ++ rest) (bits ++ stack) saved []) := by
  have first : (frameBits bits).reverse = true :: (escaped bits).reverse := by
    simp [frame_end, List.reverse_append]
  have start :
      StackProgram.run restoreFound ((5 * bits.length + 2) + 2) restoreFound.start
          (indexSlots rest stack saved (frameBits bits).reverse) =
        StackProgram.run restoreFound (5 * bits.length + 2) 2
          (indexSlots (true :: rest) stack saved (escaped bits).reverse) := by
    conv_lhs => rw [first]
    simp [restoreFound, StackProgram.run, StackProgram.step, StackMachine.branch]
  rw [show 5 * bits.length + 4 = (5 * bits.length + 2) + 2 by omega, start, restore_frame_bits]
  simp [frame_end, List.append_assoc]

private abbrev VariableControl := Sum (Fin 15) (Sum (Fin 13) (Fin 4))

/-- Read a unary variable index ahead of the item stack, duplicate its
type onto that stack and restore the context in its original order. -/
def contextVariableProgram : StackProgram.Program 3 VariableControl :=
  StackProgram.seq (indexSelect true)
    (StackProgram.seq restoreFound (StackWords.transfer 2 0))

private theorem contextBits_append (left right : List TypedSK.Ty) :
    contextBits (left ++ right) = contextBits left ++ contextBits right := by
  unfold contextBits
  rw [List.flatMap_append]

private theorem contextBits_frames (Γ : List TypedSK.Ty) :
    (Γ.map typePrefix).flatMap frameBits = contextBits Γ := by
  induction Γ <;> simp_all [contextBits]

private theorem context_frame_budget (Γ : List TypedSK.Ty) :
    skippedFrameCost (Γ.map typePrefix) ≤ 3 * (contextBits Γ).length := by
  have frameLength (bits : List Bool) : (frameBits bits).length = 2 * bits.length + 1 := by
    induction bits <;> simp_all [frameBits] <;> omega
  induction Γ with
  | nil => rfl
  | cons a rest ih =>
    simp only [contextBits, List.map_cons, List.flatMap_cons, List.length_append,
      skippedFrameCost, frameLength]
    unfold contextBits at ih
    omega

theorem contextVariable_hit (earlier : List TypedSK.Ty) (ty : TypedSK.Ty)
    (later : List TypedSK.Ty) (stack : List Bool) :
    let Γ := earlier ++ ty :: later
    ∃ time, time ≤ 5 * (contextBits earlier).length + 9 * (typePrefix ty).length + 10 ∧
      StackProgram.Exec contextVariableProgram contextVariableProgram.start
        (indexSlots (contextBits Γ) (List.replicate earlier.length true ++ false :: stack) [] [])
        time (true, indexSlots (contextBits Γ) (typePrefix ty ++ stack) [] []) := by
  let payload := typePrefix ty
  let seen := contextBits earlier
  let rest := contextBits later
  let frames := earlier.map typePrefix
  let marked := frameBits payload
  let middle := indexSlots rest stack seen.reverse marked.reverse
  let ready := indexSlots (marked ++ rest) (payload ++ stack) seen.reverse []
  have budget : skippedFrameCost frames ≤ 3 * seen.length := context_frame_budget earlier
  have selected : StackProgram.run (indexSelect true)
      (4 * payload.length + 4 + skippedFrameCost frames) 0
      (indexSlots (seen ++ (marked ++ rest)) (List.replicate earlier.length true ++ false :: stack)
        [] []) = some (true, middle) := by
    simpa only [frames, List.length_map, contextBits_frames, marked, middle, seen] using
      frameIndex_delimited_hit frames payload rest stack
  obtain ⟨chooseTime, chooseBound, choose⟩ := StackProgram.run_exists_exec _ _ _ _ _ selected
  have reconstructed :
      StackProgram.run restoreFound (5 * payload.length + 4) restoreFound.start middle =
        some (true, ready) := restore_found payload rest stack seen.reverse
  obtain ⟨restoreTime, restoreBound, restore⟩ :=
    StackProgram.run_exists_exec _ _ _ _ _ reconstructed
  have back : StackProgram.Exec (StackWords.transfer 2 0) 0 ready
      (2 * seen.length + 2) (true, indexSlots (seen ++ (marked ++ rest)) (payload ++ stack) [] []) := by
    simpa only [ready, index_read_input, index_read_saved, index_set_input, index_set_saved,
      List.length_reverse, List.reverse_reverse] using
      (StackWords.exec_transfer (k := 3) 2 0 (by decide) ready)
  have united := StackProgram.exec_seq _ _ choose (StackProgram.exec_seq _ _ restore back)
  refine ⟨chooseTime + (restoreTime + (2 * seen.length + 2)), by
    change _ ≤ 5 * seen.length + 9 * payload.length + 10
    omega, ?_⟩
  change StackProgram.Exec contextVariableProgram contextVariableProgram.start
    (indexSlots (contextBits (earlier ++ ty :: later))
      (List.replicate earlier.length true ++ false :: stack) [] [])
    _ (true, indexSlots (contextBits (earlier ++ ty :: later)) (payload ++ stack) [] [])
  rw [contextBits_append, show contextBits (ty :: later) = marked ++ rest from rfl]
  exact united

theorem contextVariable_miss (Γ : List TypedSK.Ty) (extra : Nat) (stack : List Bool) :
    ∃ time result, time ≤ 3 * (contextBits Γ).length + 3 ∧
      StackProgram.Exec contextVariableProgram contextVariableProgram.start
        (indexSlots (contextBits Γ) (List.replicate (Γ.length + extra) true ++ false :: stack) [] [])
        time (false, result) := by
  let frames := Γ.map typePrefix
  obtain ⟨out, selected⟩ := frameIndex_delimited_miss frames extra stack
  rw [contextBits_frames, List.length_map] at selected
  obtain ⟨time, bound, run⟩ := StackProgram.run_exists_exec _ _ _ _ _ selected
  have budget : skippedFrameCost frames ≤ 3 * (contextBits Γ).length := context_frame_budget Γ
  exact ⟨time, out, by omega, StackProgram.exec_seq_failure _ _ run⟩

end ContextFrames

section ReadUnary

attribute [local simp] readLeft readRight setLeft setRight

/-- Read the unary payload following an atom or variable header. Both
forms put a delimiter below all the ones. Atom mode also pushes the
prefix type tag before the delimiter-framed payload. -/
def readUnaryPayload (atom : Bool) : StackProgram.Program 1 (Fin 6) where
  start := 0
  code state :=
    let instructions : Vector (StackProgram.Op 1 (Fin 6)) 6 := #v[
      .push 1 false 1, .pop 0 5 3 2, .push 1 true 1,
      (if atom then .push 1 false 4 else .halt true), .halt true, .halt false]
    instructions[state]

private theorem readUnary_replay (atom : Bool) (name fuel : Nat) (rest saved : List Bool) :
    StackProgram.run (readUnaryPayload atom) (fuel + (2 * name + 1)) 1
        (pairRegisters (List.replicate name true ++ false :: rest) saved) =
      StackProgram.run (readUnaryPayload atom) fuel 3
        (pairRegisters rest (List.replicate name true ++ saved)) := by
  induction name generalizing saved with
  | zero =>
    simp [readUnaryPayload, StackProgram.run, StackProgram.step, StackMachine.branch]
  | succ n ih =>
    have time : fuel + (2 * (n + 1) + 1) = (fuel + (2 * n + 1)) + 2 := by omega
    have input : List.replicate (n + 1) true ++ false :: rest =
        true :: (List.replicate n true ++ false :: rest) := rfl
    have advance :
        StackProgram.run (readUnaryPayload atom) ((fuel + (2 * n + 1)) + 2) 1
            (pairRegisters (true :: (List.replicate n true ++ false :: rest)) saved) =
          StackProgram.run (readUnaryPayload atom) (fuel + (2 * n + 1)) 1
            (pairRegisters (List.replicate n true ++ false :: rest) (true :: saved)) := by
      simp [readUnaryPayload, StackProgram.run, StackProgram.step, StackMachine.branch]
    have order : List.replicate (n + 1) true ++ saved = List.replicate n true ++ true :: saved := by
      rw [List.replicate_succ', List.append_assoc] <;> rfl
    rw [time, input, advance, ih, order]

theorem readUnary_atom (name : Nat) (rest stack : List Bool) :
    StackProgram.run (readUnaryPayload true) (2 * name + 4) 0
      (pairRegisters (List.replicate name true ++ false :: rest) stack) =
      some (true, pairRegisters rest (typePrefix (.atom name) ++ stack)) := by
  have time : 2 * name + 4 = (2 + (2 * name + 1)) + 1 := by omega
  rw [time]
  have start :
      StackProgram.run (readUnaryPayload true) ((2 + (2 * name + 1)) + 1) 0
        (pairRegisters (List.replicate name true ++ false :: rest) stack) =
        StackProgram.run (readUnaryPayload true) (2 + (2 * name + 1)) 1
          (pairRegisters (List.replicate name true ++ false :: rest) (false :: stack)) := by
    simp [readUnaryPayload, StackProgram.run, StackProgram.step, setRight]
  rw [start, readUnary_replay]
  simp [readUnaryPayload, StackProgram.run, StackProgram.step, setRight, typePrefix,
    List.append_assoc]

theorem readUnary_variable (index : Nat) (rest stack : List Bool) :
    StackProgram.run (readUnaryPayload false) (2 * index + 3) 0
      (pairRegisters (List.replicate index true ++ false :: rest) stack) =
      some (true, pairRegisters rest (List.replicate index true ++ false :: stack)) := by
  have time : 2 * index + 3 = (1 + (2 * index + 1)) + 1 := by omega
  rw [time]
  have start :
      StackProgram.run (readUnaryPayload false) ((1 + (2 * index + 1)) + 1) 0
        (pairRegisters (List.replicate index true ++ false :: rest) stack) =
        StackProgram.run (readUnaryPayload false) (1 + (2 * index + 1)) 1
          (pairRegisters (List.replicate index true ++ false :: rest) (false :: stack)) := by
    simp [readUnaryPayload, StackProgram.run, StackProgram.step, setRight]
  rw [start, readUnary_replay] <;> rfl

end ReadUnary

end D5.S0.Rewriting.TypedSKStackCompile
