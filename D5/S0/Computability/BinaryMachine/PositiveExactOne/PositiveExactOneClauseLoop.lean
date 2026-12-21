/- GID: D5/S0/Computability/BinaryMachine/PositiveExactOne/PositiveExactOneClauseLoop
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Exact One Clause Loop for the binary uni-domination reduction. -/

import D5.S0.Computability.BinaryMachine.PositiveExactOne.PositiveExactOneFrames
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Foucaud45946.PositiveExactOne.Stack

open Complexity
open Complexity.StackMachine (set)

def readClauses : Code :=
  Routine.counter outer readClause (fun r _ => readClause_preserves_outer r)

abbrev parseClauses (k : Nat) : SAT.Parser (List LiteralTriple) :=
  SAT.readMany parseClauseWord k

theorem ParseBounds.change_outer {r : Registers} {n : Nat} (hb : ParseBounds n r)
    (bits : Word) : ParseBounds n (set r outer bits) := by
  constructor
  · simpa [show input ≠ outer by decide] using hb.input_le
  · simpa [show raw ≠ outer by decide] using hb.raw_le
  · intro i
    simpa [louter] using hb.literal_le i
  · simpa [show scratch ≠ outer by decide] using hb.scratch_empty

structure ClausesSuccess (n : Nat) (before after : Registers) (ts : List LiteralTriple) (rest : Word) : Prop where
  nextInput : after input = rest
  work_eq : after work =
    (SAT.writeValues encodeTriple (clauseBlocks (before fresh).length ts)).reverse ++ before work
  count_eq : (after count).length = (before count).length + 4 * ts.length
  bounds : ParseBounds n after

theorem clauseLoop_spec (n k : Nat) (r : Registers)
    (hb : ParseBounds n r) (hroom : (r fresh).length + 6 * k ≤ 4 + 8 * n)
    (hc : (r outer).length = k) :
    let out := counterResult outer readClause.eval k r
    out.time ≤ k * (clauseBudget n + 1) + 2 ∧
    (out.registers input).length ≤ (r input).length ∧
    match parseClauses k (r input) with
    | none => out.success = false
    | some (ts, rest) => out.success = true ∧ ClausesSuccess n r out.registers ts rest := by
  induction k generalizing r with
  | zero =>
    simp only [counterResult, Nat.zero_mul, Nat.zero_add, parseClauses, SAT.readMany]
    exact ⟨Nat.le_refl _, Nat.le_refl _, trivial, ⟨rfl, by simp [clauseBlocks, SAT.writeValues], rfl, hb⟩⟩
  | succ k ih =>
    let prior := set r outer (r outer).tail
    have hi : prior input = r input := by simp [prior, show input ≠ outer by decide]
    have hf : prior fresh = r fresh := by simp [prior, show fresh ≠ outer by decide]
    have hw : prior work = r work := by simp [prior, show work ≠ outer by decide]
    have ht : prior count = r count := by simp [prior, show count ≠ outer by decide]
    have hlen : (prior outer).length = k := by
      simp [prior, List.length_tail, hc]
    have hb' := hb.change_outer (r outer).tail
    have hfb : (prior fresh).length ≤ 4 + 8 * n := by rw [hf]; omega
    obtain ⟨htime, hin, hspec⟩ := readClause_spec prior hb' hfb
    let mid := readClause.eval prior
    have hmid : readClause.eval (set r outer (r outer).tail) = mid := rfl
    change mid.time ≤ _ at htime
    change (mid.registers input).length ≤ (prior input).length at hin
    rw [hi] at hin hspec
    cases hp : parseClauseWord (r input) with
    | none =>
      have hbad : mid.success = false := by simpa only [hp] using hspec
      simp only [counterResult, hmid, hbad, Bool.false_eq_true, ite_false,
        parseClauses, SAT.readMany, hp, Option.bind_eq_bind, Option.bind_none]
      refine ⟨?_, hin, trivial⟩
      change mid.time + 1 ≤ _
      rw [Nat.succ_mul]
      omega
    | some pair =>
      obtain ⟨t, rest⟩ := pair
      simp only [hp] at hspec
      obtain ⟨ok, hm⟩ := hspec
      change mid.success = true at ok
      have hremain : (mid.registers fresh).length + 6 * k ≤ 4 + 8 * n := by
        change ((readClause.eval prior).registers fresh).length + 6 * k ≤ _
        rw [hm.fresh_eq, hf]
        omega
      have hcount : (mid.registers outer).length = k :=
        (congrArg List.length hm.outer_eq).trans hlen
      obtain ⟨hloop, hinput, hout⟩ := ih mid.registers hm.bounds hremain hcount
      have htail : mid.registers input = rest := hm.nextInput
      rw [htail] at hout
      let last := counterResult outer readClause.eval k mid.registers
      simp only [counterResult, hmid, ok, ite_true,
        parseClauses, SAT.readMany, hp, Option.bind_eq_bind, Option.bind_some]
      refine ⟨?_, Nat.le_trans hinput hin, ?_⟩
      · change mid.time + last.time + 1 ≤ _
        change last.time ≤ _ at hloop
        rw [Nat.succ_mul]
        omega
      · cases hr : SAT.readMany parseClauseWord k rest with
        | none => simpa only [parseClauses, hr, Option.bind_none] using hout
        | some p =>
          obtain ⟨ts, tail⟩ := p
          simp only [parseClauses, hr] at hout
          obtain ⟨ok', hlast⟩ := hout
          simp only [Option.bind_some, Option.pure_def]
          refine ⟨ok', ⟨hlast.nextInput, ?_, ?_, hlast.bounds⟩⟩
          · change last.registers work = _
            have hwl : last.registers work =
                (SAT.writeValues encodeTriple (clauseBlocks (mid.registers fresh).length ts)).reverse ++
                  mid.registers work := hlast.work_eq
            have hwm : mid.registers work =
                (SAT.writeValues encodeTriple (clauseBlock (r fresh).length t)).reverse ++ r work := by
              rw [← hf, ← hw]
              exact hm.work_eq
            have hfm : (mid.registers fresh).length = (r fresh).length + 6 :=
              hm.fresh_eq.trans (by rw [hf])
            rw [hwl, hwm, hfm]
            simp [clauseBlocks, writeValues_append, List.append_assoc]
          · change (last.registers count).length = _
            have hcl : (last.registers count).length = (mid.registers count).length + 4 * ts.length :=
              hlast.count_eq
            have hcm : (mid.registers count).length = (r count).length + 4 :=
              hm.count_eq.trans (by rw [ht])
            rw [hcl, hcm, List.length_cons]
            omega

theorem parseClauses_eq (k : Nat) (bits : Word) :
    parseClauses k bits =
      (do
        let (f, tail) ← SAT.readMany SAT.readClause k bits
        let ts ← normalizeCNF f
        pure (ts, tail)) := by
  induction k generalizing bits with
  | zero => rfl
  | succ k ih =>
    cases hc : SAT.readClause bits with
    | none => simp [parseClauses, SAT.readMany, parseClauseWord, hc]
    | some p =>
      obtain ⟨c, rest⟩ := p
      cases hn : normalize c with
      | none =>
        cases ht : SAT.readMany SAT.readClause k rest with
        | none => simp [parseClauses, SAT.readMany, parseClauseWord, hc, hn, ht]
        | some p =>
          obtain ⟨f, tail⟩ := p
          simp [parseClauses, SAT.readMany, parseClauseWord, hc, hn, ht, normalizeCNF]
      | some t =>
        have h : parseClauseWord bits = some (t, rest) := by simp [parseClauseWord, hc, hn]
        change (do
            let (x, tail) ← parseClauseWord bits
            let (xs, tl) ← parseClauses k tail
            pure (x :: xs, tl)) = _
        rw [h]
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [ih]
        cases ht : SAT.readMany SAT.readClause k rest with
        | none => simp [SAT.readMany, hc, ht]
        | some pair =>
          obtain ⟨f, tail⟩ := pair
          cases hs : normalizeCNF f <;> simp [SAT.readMany, normalizeCNF, hc, ht, hn, hs]

def parseFormulaWord : SAT.Parser (List LiteralTriple) := SAT.readList parseClauseWord

theorem parseFormulaWord_eq (bits : Word) :
    parseFormulaWord bits = (do
      let (f, rest) ← SAT.readCNF bits
      let ts ← normalizeCNF f
      pure (ts, rest)) := by
  cases h : SAT.readNat bits with
  | none => simp [parseFormulaWord, SAT.readCNF, SAT.readList, h]
  | some p =>
    obtain ⟨k, tail⟩ := p
    simp only [parseFormulaWord, SAT.readCNF, SAT.readList, h, Option.bind_eq_bind, Option.bind_some]
    exact parseClauses_eq k tail

end Foucaud45946.PositiveExactOne.Stack
