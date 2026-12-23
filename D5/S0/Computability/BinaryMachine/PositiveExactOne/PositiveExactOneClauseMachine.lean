/- GID: D5/S0/Computability/BinaryMachine/PositiveExactOne/PositiveExactOneClauseMachine
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Exact One Clause Machine for the binary uni-domination reduction. -/

import D5.S0.Computability.BinaryMachine.PositiveExactOne.PositiveExactOneParser
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace Foucaud45946.PositiveExactOne.Stack

open Complexity
open Complexity.StackMachine (set branch)

def charge (time : Nat) (res : Result 10) : Result 10 := { res with time := time + res.time }

theorem charge_charge (a b : Nat) (res : Result 10) :
    charge a (charge b res) = charge (a + b) res := by
  simp [charge, Nat.add_assoc]

/-- A finite dispatch table for the unary prefixes zero through table length minus one. -/
def dispatch (j : Reg) : List Code → Code
  | [] => reject
  | head :: tail => Routine.peek j reject
      (Routine.drop j >>> head) (Routine.drop j >>> dispatch j tail)

def lookupDispatch (table : List Code) (bits : Word) : Option (Code × Nat × Word) :=
  match SAT.readNat bits with
  | none => none
  | some (n, rest) => match table[n]? with
    | none => none
    | some p => some (p, n, rest)

theorem dispatch_step (j : Reg) (head : Code) (table : List Code) (r : Registers)
    (b : Bool) (tl : Word) (h : r j = b :: tl) :
    (dispatch j (head :: table)).eval r =
      charge 3 ((if b then dispatch j table else head).eval (set r j tl)) := by
  cases b <;> simp [dispatch, Routine.peek, Routine.drop, branch, seqResult, charge, h] <;> omega

theorem dispatch_spec (j : Reg) (table : List Code) (r : Registers) :
    let out := (dispatch j table).eval r
    match lookupDispatch table (r j) with
    | none => out.success = false ∧ out.time ≤ 3 * table.length + 2 ∧
      (out.registers j).length ≤ (r j).length
    | some (p, n, rest) => out = charge (3 * (n + 1)) (p.eval (set r j rest)) := by
  induction table generalizing r with
  | nil =>
    cases h : SAT.readNat (r j) with
    | none => simp [lookupDispatch, h, dispatch, reject, Routine.stop]
    | some p => obtain ⟨n, rest⟩ := p; simp [lookupDispatch, h, dispatch, reject, Routine.stop]
  | cons p ps ih =>
    cases hr : r j with
    | nil =>
      simp [lookupDispatch, SAT.readNat, hr, dispatch, Routine.peek, branch, reject, Routine.stop]
    | cons b tail =>
      rw [dispatch_step j p ps r b tail hr]
      cases b with
      | false =>
        simp [lookupDispatch, SAT.readNat]
      | true =>
        let r' := set r j tail
        have hj : r' j = tail := by simp [r']
        have hh := ih r'
        rw [hj] at hh
        cases hn : SAT.readNat tail with
        | none =>
          simp [lookupDispatch, SAT.readNat, hn, charge]
          have hh' := hh
          simp [lookupDispatch, hn] at hh'
          have ht := hh'.2.1
          refine ⟨hh'.1, ?_, ?_⟩
          · change 3 + ((dispatch j ps).eval r').time ≤ _
            simp only [Nat.mul_succ]
            omega
          · have hlen := hh'.2.2
            change (((dispatch j ps).eval r').registers j).length ≤ _
            omega
        | some pair =>
          obtain ⟨n, rest⟩ := pair
          cases ht : ps[n]? with
          | none =>
            have hh' := hh
            simp [lookupDispatch, hn, ht] at hh'
            simp [lookupDispatch, SAT.readNat, hn, ht, charge]
            refine ⟨hh'.1, ?_, ?_⟩
            · have h := hh'.2.1
              change 3 + ((dispatch j ps).eval r').time ≤ _
              simp only [Nat.mul_succ]
              omega
            · have h := hh'.2.2
              change (((dispatch j ps).eval r').registers j).length ≤ _
              omega
          | some next =>
            have hh' := hh
            simp [lookupDispatch, hn, ht] at hh'
            simp [lookupDispatch, SAT.readNat, hn, ht]
            change charge 3 ((dispatch j ps).eval r') = _
            rw [hh', charge_charge]
            simp only [r', StackWords.set_overwrite, Nat.mul_succ]
            congr 1
            omega

inductive Width where
  | one | two | three

def Width.slots : Width → List (Fin 3)
  | .one => [0]
  | .two => [0, 1]
  | .three => [0, 1, 2]

def Width.padded : Width → Fin 3 × Fin 3 × Fin 3
  | .one => (0, 0, 0)
  | .two => (0, 1, 1)
  | .three => (0, 1, 2)

theorem Width.slots_length_le (w : Width) : w.slots.length ≤ 3 := by
  cases w <;> decide

theorem Width.layout (w : Width) (ls : List SAT.Literal) (h : ls.length = w.slots.length)
    (prior : Fin 3 → Word) :
    ∃ t, normalize ls = some t ∧
      saveIndices w.slots ls prior w.padded.1 = ones (complementRep t.first) ∧
      saveIndices w.slots ls prior w.padded.2.1 = ones (complementRep t.second) ∧
      saveIndices w.slots ls prior w.padded.2.2 = ones (complementRep t.third) := by
  cases w <;>
    rcases ls with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, ls⟩⟩⟩⟩
  all_goals simp [Width.slots] at h
  all_goals simp [Width.slots, Width.padded, normalize, saveIndices, saveIndex]

def parseClauseWord : SAT.Parser LiteralTriple := fun word => do
  let (c, rest) ← SAT.readClause word
  let t ← normalize c
  pure (t, rest)

def emitForWidth (w : Width) : Code := emitBlock w.padded.1 w.padded.2.1 w.padded.2.2

def clauseOfWidth (w : Width) : Code := readSlots w.slots >>> emitForWidth w

def clauseTable : List Code := [reject, clauseOfWidth .one, clauseOfWidth .two, clauseOfWidth .three]

def readClause : Code := dispatch input clauseTable

structure ClauseSuccess (n : Nat) (before after : Registers) (t : LiteralTriple) (rest : Word) :
    Prop where
  nextInput : after input = rest
  work_eq : after work =
    (SAT.writeValues encodeTriple (clauseBlock (before fresh).length t)).reverse ++ before work
  fresh_eq : (after fresh).length = (before fresh).length + 6
  count_eq : (after count).length = (before count).length + 4
  outer_eq : after outer = before outer
  bounds : ParseBounds n after

theorem commitFields_frame (r : Registers) (w : Word) (df dc : Nat) (j : Reg)
    (hw : j ≠ work) (hf : j ≠ fresh) (hc : j ≠ count) : commitFields r w df dc j = r j := by
  simp [commitFields, hw, hf, hc]

theorem commitFields_parseBounds {n : Nat} {r : Registers} (hb : ParseBounds n r)
    (w : Word) (df dc : Nat) : ParseBounds n (commitFields r w df dc) := by
  constructor
  · simpa [commitFields, show input ≠ work by decide, show input ≠ fresh by decide,
      show input ≠ count by decide] using hb.input_le
  · simpa [commitFields, show raw ≠ work by decide, show raw ≠ fresh by decide,
      show raw ≠ count by decide] using hb.raw_le
  · intro i
    simpa [commitFields, lwork, lfresh, lcount] using hb.literal_le i
  · simpa [commitFields, show scratch ≠ work by decide, show scratch ≠ fresh by decide,
      show scratch ≠ count by decide] using hb.scratch_empty

theorem blockFields_time {n : Nat} (r : Registers) (x y z : Fin 3) (hb : ParseBounds n r)
    (hf : (r fresh).length ≤ 4 + 8 * n) :
    fieldsTime r (blockFields x y z) ≤ 480 * n + 637 := by
  have hbound : ∀ a ∈ blockFields x y z, a.value r ≤ 8 * n + 9 := by
    simp only [blockFields, List.mem_cons, List.not_mem_nil, or_false]
    intro a ha
    have hx := hb.literal_le x
    have hy := hb.literal_le y
    have hz := hb.literal_le z
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Number.value] <;> omega
  have h := fieldsTime_le r _ _ hbound
  change _ ≤ (5 * (8 * n + 9) + 8) * 12 + 1 at h
  omega

def parseWidth (w : Width) : SAT.Parser LiteralTriple := fun word => do
  let (ls, rest) ← readLiterals w.slots.length word
  let t ← normalize ls
  pure (t, rest)

theorem clauseOfWidth_spec (n : Nat) (w : Width) (r : Registers) (hb : ParseBounds n r)
    (hf : (r fresh).length ≤ 4 + 8 * n) :
    let out := (clauseOfWidth w).eval r
    out.time ≤ 525 * n + 749 ∧ (out.registers input).length ≤ (r input).length ∧
    match parseWidth w (r input) with
    | none => out.success = false
    | some (t, rest) => out.success = true ∧ ClauseSuccess n r out.registers t rest := by
  obtain ⟨ht, hin, hspec⟩ := readSlots_spec n w.slots r hb
  let mid := (readSlots w.slots).eval r
  have hwidth := Nat.mul_le_mul_left (15 * n + 33) w.slots_length_le
  cases hp : readLiterals w.slots.length (r input) with
  | none =>
    simp only [hp] at hspec
    simp only [clauseOfWidth, Routine.eval_seq, seqResult, hspec, Bool.false_eq_true, ite_false,
      parseWidth, hp, Option.bind_eq_bind, Option.bind_none]
    refine ⟨?_, hin, trivial⟩
    omega
  | some pair =>
    obtain ⟨ls, rest⟩ := pair
    simp only [hp] at hspec
    obtain ⟨hok, hm⟩ := hspec
    have hlen := (SAT.readMany_eq_some SAT.readLiteral SAT.encodeLiteral SAT.readLiteral_eq_some hp).1
    obtain ⟨t, hnorm, h₁, h₂, h₃⟩ := w.layout ls hlen (indices r)
    have hx := congrFun hm.values w.padded.1
    have hy := congrFun hm.values w.padded.2.1
    have hz := congrFun hm.values w.padded.2.2
    rw [h₁] at hx
    rw [h₂] at hy
    rw [h₃] at hz
    have hw := encodedFields_block mid.registers _ _ _ _ t (congrArg List.length hm.frame.fresh)
      (by rw [show (mid.registers (literal w.padded.1)) = _ from hx, ones_length])
      (by rw [show (mid.registers (literal w.padded.2.1)) = _ from hy, ones_length])
      (by rw [show (mid.registers (literal w.padded.2.2)) = _ from hz, ones_length])
    have htime := blockFields_time mid.registers w.padded.1 w.padded.2.1 w.padded.2.2
      hm.bounds (by rw [hm.frame.fresh]; exact hf)
    have hemit := emitBlock_eval w.padded.1 w.padded.2.1 w.padded.2.2 mid.registers hm.bounds.scratch_empty
    change mid.success = true at hok
    rw [hw] at hemit
    let block := SAT.writeValues encodeTriple (clauseBlock (r fresh).length t)
    have heval : (clauseOfWidth w).eval r =
        ⟨mid.time + (fieldsTime mid.registers (blockFields w.padded.1 w.padded.2.1 w.padded.2.2) + 12),
          true, commitFields mid.registers block 6 4⟩ := by
      change seqResult mid (emitForWidth w).eval = _
      simp [seqResult, hok, emitForWidth, hemit, block]
    rw [heval]
    simp only [parseWidth, hp, Option.bind_eq_bind, Option.bind_some, hnorm, Option.pure_def]
    simp only [commitFields_frame _ _ _ _ input (by decide) (by decide) (by decide)]
    refine ⟨?_, hin, trivial, ⟨hm.nextInput, ?_, ?_, ?_, ?_, commitFields_parseBounds hm.bounds _ _ _⟩⟩
    · change mid.time + (fieldsTime mid.registers _ + 12) ≤ _
      change mid.time ≤ _ at ht
      omega
    · have hmw : mid.registers work = r work := hm.frame.work
      simp [commitFields, show work ≠ fresh by decide, show work ≠ count by decide, hmw, block]
    · have hmf : mid.registers fresh = r fresh := hm.frame.fresh
      simp [commitFields, show fresh ≠ count by decide, hmf]
      omega
    · have hmc : mid.registers count = r count := hm.frame.count
      simp [commitFields, hmc]
      omega
    · rw [commitFields_frame _ _ _ _ outer (by decide) (by decide) (by decide)]
      exact hm.frame.outer

theorem ParseBounds.input_suffix {r : Registers} {n : Nat} (h : ParseBounds n r)
    (tail : Word) (ht : tail.length ≤ (r input).length) : ParseBounds n (set r input tail) := by
  constructor
  · simpa using Nat.le_trans ht h.input_le
  · simpa [show raw ≠ input by decide] using h.raw_le
  · intro i
    simpa [linput] using h.literal_le i
  · simpa [show scratch ≠ input by decide] using h.scratch_empty

def clauseBudget (n : Nat) : Nat := 525 * n + 761

def ClauseRun (n : Nat) (r : Registers) : Prop :=
  let out := readClause.eval r
  out.time ≤ clauseBudget n ∧ (out.registers input).length ≤ (r input).length ∧
  match parseClauseWord (r input) with
  | none => out.success = false
  | some (t, rest) => out.success = true ∧ ClauseSuccess n r out.registers t rest

theorem parseClauseWord_after_header (bits rest : Word) (k : Nat)
    (h : SAT.readNat bits = some (k, rest)) :
    parseClauseWord bits = (do
      let (ls, tail) ← readLiterals k rest
      let t ← normalize ls
      pure (t, tail)) := by
  simp [parseClauseWord, SAT.readClause, SAT.readList, h]

theorem readClause_on_width {n : Nat} (w : Width) (r : Registers) (rest : Word)
    (hb : ParseBounds n r) (hf : (r fresh).length ≤ 4 + 8 * n)
    (h : SAT.readNat (r input) = some (w.slots.length, rest)) : ClauseRun n r := by
  let r' := set r input rest
  have htail := congrArg List.length (SAT.readNat_eq_some h)
  simp only [List.length_append, SATBounds.writeNat_length] at htail
  have hlen : rest.length ≤ (r input).length := by omega
  have hlookup : clauseTable[w.slots.length]? = some (clauseOfWidth w) := by cases w <;> rfl
  have hdisp := dispatch_spec input clauseTable r
  simp only [lookupDispatch, h, hlookup] at hdisp
  have hd : readClause.eval r = charge (3 * (w.slots.length + 1)) ((clauseOfWidth w).eval r') :=
    hdisp
  have hfresh : r' fresh = r fresh := by simp [r', show fresh ≠ input by decide]
  have hwork : r' work = r work := by simp [r', show work ≠ input by decide]
  have hcount : r' count = r count := by simp [r', show count ≠ input by decide]
  have houter : r' outer = r outer := by simp [r', show outer ≠ input by decide]
  obtain ⟨ht, hi, hs⟩ := clauseOfWidth_spec n w r' (hb.input_suffix rest hlen)
    (by rw [hfresh]; exact hf)
  have hw := w.slots_length_le
  dsimp only [ClauseRun]
  rw [hd, parseClauseWord_after_header _ rest _ h]
  have heq : (do
      let (ls, tl) ← readLiterals w.slots.length rest
      let t ← normalize ls
      pure (t, tl)) = parseWidth w (r' input) := by simp [parseWidth, r']
  rw [heq]
  refine ⟨?_, Nat.le_trans hi hlen, ?_⟩
  · change 3 * (w.slots.length + 1) + ((clauseOfWidth w).eval r').time ≤ clauseBudget n
    unfold clauseBudget
    omega
  · cases hp : parseWidth w (r' input) with
    | none => simpa only [hp, charge] using hs
    | some pair =>
      obtain ⟨t, tail⟩ := pair
      simp only [hp] at hs
      exact ⟨hs.1, ⟨hs.2.nextInput, hs.2.work_eq.trans (by rw [hfresh, hwork]),
        hs.2.fresh_eq.trans (by rw [hfresh]), hs.2.count_eq.trans (by rw [hcount]),
        hs.2.outer_eq.trans houter, hs.2.bounds⟩⟩

theorem readClause_of_bad_header {n : Nat} {r : Registers}
    (htable : lookupDispatch clauseTable (r input) = none)
    (hparse : parseClauseWord (r input) = none) : ClauseRun n r := by
  have hh := dispatch_spec input clauseTable r
  rw [htable] at hh
  dsimp only [ClauseRun]
  rw [hparse]
  refine ⟨?_, hh.2.2, hh.1⟩
  have ht : (readClause.eval r).time ≤ 14 := hh.2.1
  unfold clauseBudget
  omega

theorem readClause_spec {n : Nat} (r : Registers) (hb : ParseBounds n r)
    (hf : (r fresh).length ≤ 4 + 8 * n) : ClauseRun n r := by
  cases h : SAT.readNat (r input) with
  | none =>
    apply readClause_of_bad_header
    · simp [lookupDispatch, h]
    · simp [parseClauseWord, SAT.readClause, SAT.readList, h]
  | some p =>
    obtain ⟨k, rest⟩ := p
    rcases k with _ | _ | _ | _ | k
    · have hw := dispatch_spec input clauseTable r
      simp only [lookupDispatch, h] at hw
      have hh : readClause.eval r = charge 3 (reject.eval (set r input rest)) := hw
      have hlen := congrArg List.length (SAT.readNat_eq_some h)
      dsimp only [ClauseRun]
      rw [hh, parseClauseWord_after_header _ rest _ h]
      simp [SAT.readMany, normalize, charge, reject, Routine.stop, clauseBudget]
      simp at hlen
      omega
    · exact readClause_on_width .one r rest hb hf h
    · exact readClause_on_width .two r rest hb hf h
    · exact readClause_on_width .three r rest hb hf h
    · apply readClause_of_bad_header
      · simp [lookupDispatch, h, clauseTable]
      · rw [parseClauseWord_after_header _ rest _ h]
        cases hp : readLiterals (k + 1 + 1 + 1 + 1) rest with
        | none => simp
        | some pair =>
          obtain ⟨ls, tail⟩ := pair
          have hlen := (SAT.readMany_eq_some SAT.readLiteral SAT.encodeLiteral
            SAT.readLiteral_eq_some hp).1
          have hnorm : normalize ls = none := by
            cases ht : normalize ls with
            | none => rfl
            | some t =>
              have hh := (normalize_some.mp ⟨t, ht⟩).2
              omega
          simp [hnorm]

end Foucaud45946.PositiveExactOne.Stack
