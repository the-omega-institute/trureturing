/- GID: D5/S0/Rewriting/TypedSKStackFrames
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKStackFrames
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The finite framing primitives preserve complete internal type words and unary payloads. -/

import D5.S0.Computability.BinaryMachine.StackProgram
import D5.S0.Rewriting.TypedSK
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKStackCompile

open Complexity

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
