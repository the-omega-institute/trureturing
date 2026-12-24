/- GID: D5/S0/Computability/BinaryMachine/PositiveExactOne/PositiveExactOneWholeWord
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Exact One Whole Word for the binary uni-domination reduction. -/

import D5.S0.Computability.BinaryMachine.PositiveExactOne.PositiveExactOneInitialization
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Foucaud45946.PositiveExactOne.Stack

open Complexity
open Complexity.StackMachine (set branch)

def parseAndEmit : Code := Routine.unary input outer (by decide) >>> readClauses

def parseBudget (n : Nat) : Nat := n * (clauseBudget n + 1) + 2 * n + 6

structure Payload (word : Word) (after : Registers) (ts : List LiteralTriple) (rest : Word) :
    Prop where
  nextInput : after input = rest
  work_eq : after work = (SAT.writeValues encodeTriple (build word.length ts)).reverse
  count_eq : (after count).length = (build word.length ts).length
  scratch_empty : after scratch = []

theorem parseAndEmit_spec (word : Word) (r : Registers) (hr : Prepared word r) :
    let out := parseAndEmit.eval r
    out.time ≤ parseBudget word.length ∧ (out.registers input).length ≤ word.length ∧
    match parseFormulaWord word with
    | none => out.success = false
    | some (ts, rest) => out.success = true ∧ Payload word out.registers ts rest := by
  cases h : SAT.readNat word with
  | none =>
    have he : (Routine.unary input outer (by decide)).eval r = ⟨2 * word.length + 4, false,
        set (set r input []) outer (ones word.length)⟩ := by
      simp [Routine.unary, StackParse.readUnaryResult, StackParse.readUnaryTime, hr.input_eq,
        hr.outer_empty, h, ones]
    simp only [parseAndEmit, Routine.eval_seq, he, seqResult, Bool.false_eq_true, ite_false,
      parseFormulaWord, SAT.readList, h, Option.bind_eq_bind, Option.bind_none]
    refine ⟨?_, ?_, trivial⟩
    · simp [parseBudget]
      omega
    · simp [show input ≠ outer by decide]
  | some pair =>
    obtain ⟨k, rest⟩ := pair
    let s := set (set r input rest) outer (ones k)
    have he : (Routine.unary input outer (by decide)).eval r = ⟨2 * k + 4, true, s⟩ := by
      simp [Routine.unary, StackParse.readUnaryResult, StackParse.readUnaryTime, hr.input_eq,
        hr.outer_empty, h, s, ones]
    have hlen := congrArg List.length (SAT.readNat_eq_some h)
    simp only [List.length_append, SATBounds.writeNat_length] at hlen
    have hf : s fresh = r fresh := by simp [s, show fresh ≠ outer by decide, show fresh ≠ input by decide]
    have hw : s work = r work := by simp [s, show work ≠ outer by decide, show work ≠ input by decide]
    have hc : s count = r count := by simp [s, show count ≠ outer by decide, show count ≠ input by decide]
    have hi : s input = rest := by simp [s, show input ≠ outer by decide]
    have hs : ParseBounds word.length s :=
      (hr.bounds.input_suffix rest (by rw [hr.input_eq]; omega)).change_outer (ones k)
    have hroom : (s fresh).length + 6 * k ≤ 4 + 8 * word.length := by
      rw [hf, hr.fresh_eq]
      simp only [clauseBase]
      omega
    have houtLen : (s outer).length = k := by simp [s]
    obtain ⟨ht, hin, hparse⟩ := clauseLoop_spec word.length k s hs hroom houtLen
    let out := counterResult outer readClause.eval k s
    have hev : readClauses.eval s = out := by
      change counterResult outer readClause.eval (s outer).length s = _
      rw [houtLen]
    rw [hi] at hparse hin
    have hprogram : parseAndEmit.eval r = ⟨2 * k + 4 + out.time, out.success, out.registers⟩ := by
      change seqResult ((Routine.unary input outer (by decide)).eval r) readClauses.eval = _
      simp only [he, seqResult, ite_true, hev]
    rw [hprogram]
    simp only [parseFormulaWord, SAT.readList, h, Option.bind_eq_bind, Option.bind_some]
    refine ⟨?_, Nat.le_trans hin (by omega), ?_⟩
    · have hm := Nat.mul_le_mul_right (clauseBudget word.length + 1) (show k ≤ word.length by omega)
      change 2 * k + 4 + out.time ≤ parseBudget word.length
      change out.time ≤ _ at ht
      unfold parseBudget
      omega
    · cases p : SAT.readMany parseClauseWord k rest with
      | none => simpa only [parseClauses, p] using hparse
      | some pair =>
        obtain ⟨ts, tail⟩ := pair
        simp only [parseClauses, p] at hparse
        obtain ⟨hgood, ho⟩ := hparse
        refine ⟨hgood, ⟨ho.nextInput, ?_, ?_, ho.bounds.scratch_empty⟩⟩
        · change out.registers work = _
          have hwork := ho.work_eq
          change out.registers work = _ at hwork
          rw [hwork, hf, hw, hr.fresh_eq, hr.work_eq]
          simp [build, writeValues_append]
        · change (out.registers count).length = _
          have hcount := ho.count_eq
          change (out.registers count).length = _ at hcount
          rw [hcount, hc, hr.count_eq, build_length]

def testEnd : Code := Routine.peek input (Routine.stop 10 true) reject reject

theorem testEnd_eval (r : Registers) : testEnd.eval r = ⟨2, (r input).isEmpty, r⟩ := by
  cases h : r input with
  | nil => simp [testEnd, Routine.peek, Routine.stop, h, branch]
  | cons b rest =>
    cases b <;> simp [testEnd, Routine.peek, Routine.stop, h, branch, reject]

def readWhole : Code := parseAndEmit >>> testEnd

def normalizedWord (word : Word) : Option (List LiteralTriple) :=
  match parseFormulaWord word with
  | some (ts, []) => some ts
  | _ => none

theorem normalizedWord_eq (word : Word) :
    normalizedWord word =
      match SAT.decode word with
      | none => none
      | some f => normalizeCNF f := by
  unfold normalizedWord
  rw [parseFormulaWord_eq]
  cases hp : SAT.readCNF word with
  | none => simp [SAT.decode, hp]
  | some pair =>
    obtain ⟨f, tail⟩ := pair
    cases tail <;> cases hn : normalizeCNF f <;> simp [SAT.decode, hp, hn]

theorem reduceFormula_eq_normalized (word : Word) :
    reduceFormula word =
      match normalizedWord word with
      | none => noFormula
      | some ts => build word.length ts := by
  rw [normalizedWord_eq]
  cases hp : SAT.decode word with
  | none => simp [reduceFormula, hp]
  | some f =>
    rw [reduceFormula, hp]
    cases hn : normalizeCNF f <;> simp [reduceCNF, hn]

theorem readWhole_spec (word : Word) (r : Registers) (h : Prepared word r) :
    let out := readWhole.eval r
    out.time ≤ parseBudget word.length + 2 ∧ (out.registers input).length ≤ word.length ∧
    match normalizedWord word with
    | none => out.success = false
    | some ts => out.success = true ∧ Payload word out.registers ts [] := by
  obtain ⟨ht, hi, hp⟩ := parseAndEmit_spec word r h
  let mid := parseAndEmit.eval r
  change mid.time ≤ _ at ht
  cases hh : parseFormulaWord word with
  | none =>
    have hs : mid.success = false := by simpa only [hh] using hp
    have he : readWhole.eval r = mid := by
      change seqResult mid testEnd.eval = _
      simp [seqResult, hs]
    rw [he]
    exact ⟨by omega, hi, by simpa only [normalizedWord, hh] using hs⟩
  | some p =>
    obtain ⟨ts, rest⟩ := p
    simp only [hh] at hp
    obtain ⟨hs, hpay⟩ := hp
    change mid.success = true at hs
    have hm : mid.registers input = rest := hpay.nextInput
    have he : readWhole.eval r = ⟨mid.time + 2, rest.isEmpty, mid.registers⟩ := by
      change seqResult mid testEnd.eval = _
      simp only [seqResult, hs, ite_true, testEnd_eval, hm]
    rw [he]
    refine ⟨Nat.add_le_add_right ht _, hi, ?_⟩
    cases rest with
    | nil =>
      rw [show normalizedWord word = some ts by simp [normalizedWord, hh]]
      exact ⟨rfl, hpay⟩
    | cons b tl => simp [normalizedWord, hh]

end Foucaud45946.PositiveExactOne.Stack
