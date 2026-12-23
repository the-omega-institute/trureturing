/- GID: D5/S0/Computability/BinaryMachine/PositiveExactOne/PositiveExactOneParser
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Exact One Parser for the binary uni-domination reduction. -/

import D5.S0.Computability.BinaryMachine.PositiveExactOne.PositiveExactOneEmitter
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace Foucaud45946.PositiveExactOne.Stack

open Complexity
open Complexity.StackMachine (set branch)
open Complexity.StackWords (set_unchanged)

def reject : Code := Routine.stop 10 false

def readSigned (slot : Fin 3) (sign : Bool) : Code :=
  Routine.drop input >>> Routine.unary input raw (by decide) >>>
  Routine.clear (literal slot) >>>
  Routine.addLength raw (literal slot) scratch
    (Ne.symm (literal_ne_fixed slot (by decide))) (by decide) (literal_ne_fixed slot (by decide)) >>>
  Routine.addLength raw (literal slot) scratch
    (Ne.symm (literal_ne_fixed slot (by decide))) (by decide) (literal_ne_fixed slot (by decide)) >>>
  increment (literal slot) (if sign then 5 else 4)

def readLiteral (slot : Fin 3) : Code :=
  Routine.peek input reject (readSigned slot false) (readSigned slot true)

def parsedLiteral (r : Registers) (slot : Fin 3) (l : SAT.Literal) (rest : Word) : Registers :=
  set (set (set r input rest) raw (ones l.var)) (literal slot) (ones (complementRep l))

theorem linput (i : Fin 3) : literal i ≠ input := literal_ne_fixed i (by decide)
theorem lraw (i : Fin 3) : literal i ≠ raw := literal_ne_fixed i (by decide)
theorem lscratch (i : Fin 3) : literal i ≠ scratch := literal_ne_fixed i (by decide)
theorem lfresh (i : Fin 3) : literal i ≠ fresh := literal_ne_fixed i (by decide)
theorem lwork (i : Fin 3) : literal i ≠ work := literal_ne_fixed i (by decide)
theorem louter (i : Fin 3) : literal i ≠ outer := literal_ne_fixed i (by decide)
theorem lcount (i : Fin 3) : literal i ≠ count := literal_ne_fixed i (by decide)

theorem readLiteral_empty (slot : Fin 3) (r : Registers) (h : r input = []) :
    (readLiteral slot).eval r = ⟨2, false, r⟩ := by
  simp [readLiteral, Routine.peek, branch, h, reject, Routine.stop]

theorem readLiteral_badUnary (slot : Fin 3) (r : Registers) (sign : Bool) (tail : Word)
    (h : r input = sign :: tail) (ht : SAT.readNat tail = none) :
    (readLiteral slot).eval r = ⟨(r raw).length + 2 * tail.length + 7, false,
      set (set r input []) raw (ones tail.length)⟩ := by
  cases sign <;>
    simp [readLiteral, Routine.peek, branch, h, readSigned, Routine.drop, Routine.unary, seqResult,
      StackParse.readUnaryResult, StackParse.readUnaryTime, ht, ones,
      show raw ≠ input by decide] <;> omega

theorem readLiteral_goodUnary (slot : Fin 3) (r : Registers) (sign : Bool) (tail rest : Word)
    (v : Nat) (h : r input = sign :: tail) (ht : SAT.readNat tail = some (v, rest))
    (hs : r scratch = []) :
    (readLiteral slot).eval r = ⟨(r raw).length + (r (literal slot)).length +
      12 * v + (if sign then 5 else 4) + 22, true, parsedLiteral r slot ⟨v, sign⟩ rest⟩ := by
  let a := set (set r input rest) raw (ones v)
  have hsa : a scratch = [] := by
    simp [a, hs, show scratch ≠ raw by decide, show scratch ≠ input by decide]
  have hkeep (w : Word) : set (set a (literal slot) w) scratch [] = set a (literal slot) w := by
    have hsp : (set a (literal slot) w) scratch = [] :=
      (StackMachine.set_other a (Ne.symm (lscratch slot)) w).trans hsa
    exact hsp ▸ set_unchanged _ _
  have oldLit : a (literal slot) = r (literal slot) := by simp [a, linput, lraw]
  have hunary : (Routine.unary input raw (by decide)).eval (set r input tail) =
      ⟨(r raw).length + 2 * v + 4, true, a⟩ := by
    simp [Routine.unary, StackParse.readUnaryResult, StackParse.readUnaryTime, ht, a, ones,
      show raw ≠ input by decide]
  have hdrop : (Routine.drop input).eval r = ⟨2, true, set r input tail⟩ := by
    simp [Routine.drop, h]
  have hnum (k : Nat) : (Routine.addLength raw (literal slot) scratch
      (Ne.symm (lraw slot)) (by decide) (lscratch slot)).eval (set a (literal slot) (ones k)) =
      ⟨5 * v + 6, true, set a (literal slot) (ones (v + k))⟩ := by
    have ha : a raw = ones v := by simp [a]
    simp only [Routine.addLength, StackMachine.set_other _ (Ne.symm (lscratch slot)), hsa,
      List.length_nil, Nat.zero_add, StackMachine.set_other _ (Ne.symm (lraw slot)),
      ha, ones_length, hkeep, StackMachine.set_same, StackWords.set_overwrite]
    congr 2
    exact ones_add v k
  have hsign : (readSigned slot sign).eval r =
      ⟨(r raw).length + (r (literal slot)).length + 12 * v + (if sign then 5 else 4) + 21,
        true, parsedLiteral r slot ⟨v, sign⟩ rest⟩ := by
    rw [readSigned, Routine.eval_seq, hdrop]
    simp only [seqResult, ite_true]
    rw [Routine.eval_seq, hunary]
    simp only [seqResult, ite_true, Routine.eval_seq, Routine.clear, oldLit]
    change _ = _
    rw [show ([] : Word) = ones 0 by rfl, hnum 0]
    simp only [ite_true]
    rw [hnum (v + 0)]
    simp only [ite_true, increment_eval, StackMachine.set_same,
      StackWords.set_overwrite, ones_add, parsedLiteral, complementRep, positiveRep, negativeRep]
    cases sign <;> simp [a, Nat.add_zero]
    all_goals constructor
    all_goals first | omega | congr 2 <;> omega
  cases sign <;> simp [readLiteral, Routine.peek, branch, h, hsign] <;> omega

theorem readLiteral_success (slot : Fin 3) (r : Registers) (l : SAT.Literal) (rest : Word)
    (h : SAT.readLiteral (r input) = some (l, rest)) (hs : r scratch = []) :
    (readLiteral slot).eval r = ⟨(r raw).length + (r (literal slot)).length +
      12 * l.var + (if l.positive then 5 else 4) + 22, true, parsedLiteral r slot l rest⟩ := by
  cases hw : r input with
  | nil => simp [SAT.readLiteral, hw] at h
  | cons b tail =>
    cases hn : SAT.readNat tail with
    | none => simp [SAT.readLiteral, hw, hn] at h
    | some p =>
      obtain ⟨v, tl⟩ := p
      simp [SAT.readLiteral, hw, hn] at h
      obtain ⟨rfl, rfl⟩ := h
      exact readLiteral_goodUnary slot r b tail _ v hw hn hs

theorem readLiteral_failure (slot : Fin 3) (r : Registers)
    (h : SAT.readLiteral (r input) = none) :
    let out := (readLiteral slot).eval r
    out.success = false ∧ out.time ≤ (r raw).length + 2 * (r input).length + 7 ∧
      (out.registers input).length ≤ (r input).length := by
  cases hw : r input with
  | nil =>
    rw [readLiteral_empty slot r hw]
    simp [hw]
  | cons b tail =>
    cases hn : SAT.readNat tail with
    | none =>
      rw [readLiteral_badUnary slot r b tail hw hn]
      simp [show input ≠ raw by decide]
      omega
    | some p =>
      obtain ⟨v, tl⟩ := p
      simp [SAT.readLiteral, hw, hn] at h

structure ParseBounds (n : Nat) (r : Registers) : Prop where
  input_le : (r input).length ≤ n
  raw_le : (r raw).length ≤ n
  literal_le : ∀ i : Fin 3, (r (literal i)).length ≤ 2 * n + 5
  scratch_empty : r scratch = []

def ParserFrame (r s : Registers) : Prop :=
  ∀ j : Reg, j ≠ input → j ≠ raw → (∀ i : Fin 3, j ≠ literal i) → s j = r j

theorem ParserFrame.trans {r s u : Registers} (h₁ : ParserFrame r s) (h₂ : ParserFrame s u) :
    ParserFrame r u := fun j hi hr hl => (h₂ j hi hr hl).trans (h₁ j hi hr hl)

theorem ParserFrame.work {r s : Registers} (h : ParserFrame r s) : s work = r work :=
  h _ (by decide) (by decide) (fun i => Ne.symm (lwork i))

theorem ParserFrame.fresh {r s : Registers} (h : ParserFrame r s) : s fresh = r fresh :=
  h _ (by decide) (by decide) (fun i => Ne.symm (lfresh i))

theorem ParserFrame.count {r s : Registers} (h : ParserFrame r s) : s count = r count :=
  h _ (by decide) (by decide) (fun i => Ne.symm (lcount i))

theorem ParserFrame.outer {r s : Registers} (h : ParserFrame r s) : s outer = r outer :=
  h _ (by decide) (by decide) (fun i => Ne.symm (louter i))

def indices (r : Registers) : Fin 3 → Word := fun i => r (literal i)

def saveIndex (prior : Fin 3 → Word) (slot : Fin 3) (l : SAT.Literal) : Fin 3 → Word :=
  fun i => if i = slot then ones (complementRep l) else prior i

def saveIndices : List (Fin 3) → List SAT.Literal → (Fin 3 → Word) → (Fin 3 → Word)
  | i :: is, l :: ls, prior => saveIndices is ls (saveIndex prior i l)
  | _, _, prior => prior

theorem parsedLiteral_input (r : Registers) (i : Fin 3) (l : SAT.Literal) (rest : Word) :
    parsedLiteral r i l rest input = rest := by
  simp [parsedLiteral, Ne.symm (linput i), show input ≠ raw by decide]

theorem parsedLiteral_frame (r : Registers) (i : Fin 3) (l : SAT.Literal) (rest : Word) :
    ParserFrame r (parsedLiteral r i l rest) := by
  intro j hi hr hl
  simp [parsedLiteral, hi, hr, hl]

theorem parsedLiteral_indices (r : Registers) (i : Fin 3) (l : SAT.Literal) (rest : Word) :
    indices (parsedLiteral r i l rest) = saveIndex (indices r) i l := by
  funext j
  by_cases h : j = i
  · subst j
    simp [indices, saveIndex, parsedLiteral]
  · simp [indices, saveIndex, parsedLiteral, h, literal_ne_literal h, lraw, linput]

theorem readLiteral_sizes {r : Registers} {l : SAT.Literal} {rest : Word}
    (h : SAT.readLiteral (r input) = some (l, rest)) :
    l.var + 2 + rest.length = (r input).length := by
  have he := congrArg List.length (SAT.readLiteral_eq_some h)
  simpa [SATBounds.encodeLiteral_length] using he.symm

theorem complementRep_le (l : SAT.Literal) : complementRep l ≤ 2 * l.var + 5 := by
  rcases l with ⟨v, b⟩
  cases b <;> simp [complementRep, positiveRep, negativeRep] <;> omega

theorem parsedLiteral_bounds {r : Registers} {l : SAT.Literal} {rest : Word} {n : Nat}
    (hb : ParseBounds n r) (h : SAT.readLiteral (r input) = some (l, rest)) (i : Fin 3) :
    ParseBounds n (parsedLiteral r i l rest) := by
  have hlen := readLiteral_sizes h
  have hi := hb.input_le
  constructor
  · rw [parsedLiteral_input]
    omega
  · simp [parsedLiteral, Ne.symm (lraw i)]
    omega
  · intro j
    have hj := hb.literal_le j
    have hx := complementRep_le l
    change (indices (parsedLiteral r i l rest) j).length ≤ _
    rw [parsedLiteral_indices]
    by_cases he : j = i
    · simp [saveIndex, he]
      omega
    · simpa [saveIndex, he, indices] using hj
  · rw [parsedLiteral_frame r i l rest _ (by decide) (by decide) (fun j => Ne.symm (lscratch j))]
    exact hb.scratch_empty

theorem readLiteral_success_time {r : Registers} {l : SAT.Literal} {rest : Word} {n : Nat}
    (hb : ParseBounds n r) (h : SAT.readLiteral (r input) = some (l, rest)) (i : Fin 3) :
    ((readLiteral i).eval r).time ≤ 15 * n + 32 := by
  rw [readLiteral_success i r l rest h hb.scratch_empty]
  have hlen := readLiteral_sizes h
  have hi := hb.input_le
  have hr := hb.raw_le
  have hl := hb.literal_le i
  have hc : (if l.positive then 5 else 4) ≤ 5 := by split <;> decide
  dsimp only
  omega

def readSlots : List (Fin 3) → Code
  | [] => Routine.stop 10 true
  | i :: is => readLiteral i >>> readSlots is

abbrev readLiterals (n : Nat) : SAT.Parser (List SAT.Literal) :=
  SAT.readMany SAT.readLiteral n

structure SlotsSuccess (n : Nat) (before after : Registers) (slots : List (Fin 3))
    (ls : List SAT.Literal) (rest : Word) : Prop where
  nextInput : after input = rest
  values : indices after = saveIndices slots ls (indices before)
  frame : ParserFrame before after
  bounds : ParseBounds n after

theorem readSlots_spec (n : Nat) (slots : List (Fin 3)) (r : Registers)
    (hb : ParseBounds n r) :
    let out := (readSlots slots).eval r
    out.time ≤ (15 * n + 33) * slots.length + 1 ∧
    (out.registers input).length ≤ (r input).length ∧
    match readLiterals slots.length (r input) with
    | none => out.success = false
    | some (ls, rest) => out.success = true ∧ SlotsSuccess n r out.registers slots ls rest := by
  induction slots generalizing r with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, ⟨rfl, rfl, fun _ _ _ _ => rfl, hb⟩⟩
  | cons i is ih =>
    cases hl : SAT.readLiteral (r input) with
    | none =>
      have h := readLiteral_failure i r hl
      simp only [readSlots, Routine.eval_seq, seqResult, h.1, Bool.false_eq_true, ite_false,
        List.length_cons, SAT.readMany, hl, Option.bind_eq_bind, Option.bind_none]
      refine ⟨?_, h.2.2, trivial⟩
      have hr := hb.raw_le
      have hi := hb.input_le
      have ht := h.2.1
      rw [Nat.mul_succ]
      omega
    | some p =>
      obtain ⟨l, rest⟩ := p
      let s := parsedLiteral r i l rest
      have hs : s input = rest := parsedLiteral_input r i l rest
      have hb' := parsedLiteral_bounds hb hl i
      have ht := readLiteral_success_time hb hl i
      have hlen := readLiteral_sizes hl
      obtain ⟨htail, hinput, hspec⟩ := ih s hb'
      rw [hs] at hspec hinput
      have he := readLiteral_success i r l rest hl hb.scratch_empty
      simp only [readSlots, Routine.eval_seq, seqResult, he, ite_true, List.length_cons,
        SAT.readMany, hl, Option.bind_eq_bind, Option.bind_some]
      refine ⟨?_, ?_, ?_⟩
      · rw [he] at ht
        dsimp only at ht
        simp only [Nat.mul_succ]
        change _ + ((readSlots is).eval s).time ≤ _
        omega
      · change (((readSlots is).eval s).registers input).length ≤ (r input).length
        omega
      · cases hp : SAT.readMany SAT.readLiteral is.length rest with
        | none =>
          simpa only [readLiterals, hp, Option.bind_none] using hspec
        | some p =>
          obtain ⟨ls, tl⟩ := p
          simp only [readLiterals, hp] at hspec
          simp only [Option.bind_some, Option.pure_def]
          obtain ⟨hok, hh⟩ := hspec
          refine ⟨hok, ⟨hh.nextInput, ?_, (parsedLiteral_frame r i l rest).trans hh.frame, hh.bounds⟩⟩
          rw [hh.values, parsedLiteral_indices]
          rfl

end Foucaud45946.PositiveExactOne.Stack
