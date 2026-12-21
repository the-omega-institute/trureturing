/- GID: D5/S0/Computability/BinaryMachine/PositiveExactOne/PositiveExactOneInitialization
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Exact One Initialization for the binary uni-domination reduction. -/

import D5.S0.Computability.BinaryMachine.PositiveExactOne.PositiveExactOneClauseLoop
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Foucaud45946.PositiveExactOne.Stack

open Complexity
open Complexity.StackMachine (set)

def emitReps : Code := Routine.counter supply emitRep
  (fun r _ => preserves_emitRep (by decide) (by decide) (by decide) (by decide) r)

theorem repFields_time {r : Registers} {v n : Nat} (hf : (r fresh).length = positiveRep v)
    (hv : v ≤ n) : fieldsTime r repFields ≤ 30 * n + 100 := by
  have h : ∀ x ∈ repFields, x.value r ≤ 2 * n + 5 := by
    intro x hx
    simp only [repFields, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp only [Number.value, hf, positiveRep] <;> omega
  have htime := fieldsTime_le r repFields (2 * n + 5) h
  change _ ≤ (5 * (2 * n + 5) + 8) * 3 + 1 at htime
  omega

abbrev repRange (v k : Nat) : Formula := (List.range' v k).map repClause

structure RepsSuccess (n v k : Nat) (before after : Registers) : Prop where
  nextInput : after input = before input
  work_eq : after work = (SAT.writeValues encodeTriple (repRange v k)).reverse ++ before work
  fresh_eq : (after fresh).length = positiveRep (v + k)
  count_eq : (after count).length = (before count).length + k
  outer_eq : after outer = before outer
  bounds : ParseBounds n after

theorem repLoop_spec (n k v : Nat) (r : Registers) (hb : ParseBounds n r)
    (hv : v + k ≤ n) (hf : (r fresh).length = positiveRep v) :
    let out := counterResult supply emitRep.eval k r
    out.time ≤ k * (30 * n + 106) + 2 ∧ out.success = true ∧ RepsSuccess n v k r out.registers := by
  induction k generalizing r v with
  | zero =>
    simp only [counterResult, Nat.zero_mul, Nat.zero_add]
    exact ⟨Nat.le_refl _, trivial, ⟨rfl, rfl, hf, rfl, rfl, hb⟩⟩
  | succ k ih =>
    let s := set r supply (r supply).tail
    have hs (j : Reg) (h : j ≠ supply) : s j = r j := StackMachine.set_other r h _
    have hbs : ParseBounds n s :=
      ⟨by rw [hs input (by decide)]; exact hb.input_le,
        by rw [hs raw (by decide)]; exact hb.raw_le,
        fun i => by rw [hs _ (literal_ne_fixed i (by decide))]; exact hb.literal_le i,
        (hs scratch (by decide)).trans hb.scratch_empty⟩
    have hfs := (congrArg List.length (hs fresh (by decide))).trans hf
    let w := encodeTriple (repClause v)
    let m := commitFields s w 2 1
    have hprog : emitRep.eval s = ⟨fieldsTime s repFields + 5, true, m⟩ := by
      rw [emitRep_eval s hbs.scratch_empty, encodedFields_rep s v hfs]
    have hfm : (m fresh).length = positiveRep (v + 1) := by
      simp [m, commitFields, show fresh ≠ count by decide, hfs, positiveRep]
      omega
    have hcm : (m count).length = (r count).length + 1 := by
      simp [m, commitFields, hs count (by decide)]
      omega
    have hwm : m work = w.reverse ++ r work := by
      simp [m, commitFields, show work ≠ count by decide, show work ≠ fresh by decide, hs work (by decide)]
    have hmi : m input = r input :=
      (commitFields_frame _ _ _ _ input (by decide) (by decide) (by decide)).trans (hs input (by decide))
    have hmo : m outer = r outer :=
      (commitFields_frame _ _ _ _ outer (by decide) (by decide) (by decide)).trans (hs outer (by decide))
    have hb' := commitFields_parseBounds hbs w 2 1
    obtain ⟨htail, hsucc, hspec⟩ := ih (v + 1) m hb' (by omega) hfm
    have ht := repFields_time hfs (show v ≤ n by omega)
    let last := counterResult supply emitRep.eval k m
    have hstep : emitRep.eval (set r supply (r supply).tail) = emitRep.eval s := rfl
    simp only [counterResult, hstep, hprog, ite_true]
    refine ⟨?_, hsucc, ⟨hspec.nextInput.trans hmi, ?_, ?_, ?_, hspec.outer_eq.trans hmo, hspec.bounds⟩⟩
    · change fieldsTime s repFields + 5 + last.time + 1 ≤ _
      change last.time ≤ _ at htail
      rw [Nat.succ_mul]
      omega
    · change last.registers work = _
      have h := hspec.work_eq
      change last.registers work = _ at h
      rw [h, hwm]
      have hrange : repRange v (k + 1) = repClause v :: repRange (v + 1) k := rfl
      rw [hrange]
      simp [w, SAT.writeValues, List.append_assoc]
    · change (last.registers fresh).length = _
      have h := hspec.fresh_eq
      change (last.registers fresh).length = _ at h
      rw [h, show v + 1 + k = v + (k + 1) by omega]
    · change (last.registers count).length = _
      have h := hspec.count_eq
      change (last.registers count).length = _ at h
      rw [h, hcm]
      omega

def initRegs (word : Word) : Registers := fun j => if j = input then word else []

def wheelWord : Word := SAT.writeValues encodeTriple wheel

def prepare : Code :=
  Routine.addLength input supply scratch (by decide) (by decide) (by decide) >>>
    Routine.prepend work wheelWord.reverse >>> increment fresh 4 >>> increment count 3

def prepared (word : Word) : Registers :=
  set (set (set (set (initRegs word) supply (ones word.length)) work wheelWord.reverse)
    fresh (ones 4)) count (ones 3)

theorem prepare_eval (word : Word) :
    prepare.eval (initRegs word) = ⟨5 * word.length + 37, true, prepared word⟩ := by
  have hs : set (initRegs word) scratch [] = initRegs word := by
    apply StackWords.set_unchanged
  simp [prepare, prepared, seqResult, Routine.addLength, Routine.prepend, increment_eval, hs,
    initRegs, show scratch ≠ input by decide, show supply ≠ input by decide,
    show work ≠ supply by decide, show work ≠ input by decide, show fresh ≠ work by decide,
    show fresh ≠ supply by decide, show fresh ≠ input by decide,
    show count ≠ fresh by decide, show count ≠ work by decide, show count ≠ supply by decide,
    show count ≠ input by decide, ones, show wheelWord.length = 21 by decide]

theorem prepared_get (word : Word) (j : Reg)
    (hs : j ≠ supply) (hw : j ≠ work) (hf : j ≠ fresh) (hc : j ≠ count) :
    prepared word j = initRegs word j := by
  simp [prepared, hs, hw, hf, hc]

theorem prepared_bounds (word : Word) : ParseBounds word.length (prepared word) := by
  have h (j : Reg) (hs : j ≠ supply) (hw : j ≠ work) (hf : j ≠ fresh) (hc : j ≠ count) :
      prepared word j = (if j = input then word else []) :=
    prepared_get word j hs hw hf hc
  constructor
  · rw [h input (by decide) (by decide) (by decide) (by decide)]
    simp
  · rw [h raw (by decide) (by decide) (by decide) (by decide)]
    simp [show raw ≠ input by decide]
  · intro i
    rw [h (literal i) (literal_ne_fixed i (by decide)) (lwork i) (lfresh i) (lcount i)]
    simp [linput]
  · rw [h scratch (by decide) (by decide) (by decide) (by decide)]
    simp [show scratch ≠ input by decide]

def prepareAndEmitReps : Code := prepare >>> emitReps

structure Prepared (word : Word) (r : Registers) : Prop where
  input_eq : r input = word
  work_eq : r work = (SAT.writeValues encodeTriple (wheel ++ repClauses word.length)).reverse
  fresh_eq : (r fresh).length = clauseBase word.length
  count_eq : (r count).length = 3 + word.length
  outer_empty : r outer = []
  bounds : ParseBounds word.length r

theorem prepareAndEmitReps_spec (word : Word) :
    let out := prepareAndEmitReps.eval (initRegs word)
    out.time ≤ word.length * (30 * word.length + 111) + 46 ∧
      out.success = true ∧ Prepared word out.registers := by
  let r := prepared word
  have hb := prepared_bounds word
  have hs : (r supply).length = word.length := by
    simp [r, prepared, show supply ≠ count by decide, show supply ≠ fresh by decide, show supply ≠ work by decide]
  have hfs : (r fresh).length = positiveRep 0 := by
    simp [r, prepared, show fresh ≠ count by decide, positiveRep]
  have hc : (r count).length = 3 := by simp [r, prepared]
  have hw : r work = wheelWord.reverse := by
    simp [r, prepared, show work ≠ count by decide, show work ≠ fresh by decide]
  have hi : r input = word := by
    change prepared word input = word
    rw [prepared_get word input (by decide) (by decide) (by decide) (by decide)]
    simp [initRegs]
  have ho : r outer = [] := by
    change prepared word outer = []
    rw [prepared_get word outer (by decide) (by decide) (by decide) (by decide)]
    simp [initRegs, show outer ≠ input by decide]
  obtain ⟨ht, hsc, hr⟩ := repLoop_spec word.length word.length 0 r hb (by simp) hfs
  let tail := counterResult supply emitRep.eval word.length r
  have he : emitReps.eval r = tail := by
    change counterResult supply emitRep.eval (r supply).length r = _
    rw [hs]
  have heval : prepareAndEmitReps.eval (initRegs word) =
      ⟨5 * word.length + 37 + tail.time, tail.success, tail.registers⟩ := by
    change seqResult (prepare.eval (initRegs word)) emitReps.eval = _
    rw [prepare_eval]
    change seqResult ⟨_, true, r⟩ emitReps.eval = _
    simp only [seqResult, ite_true, he]
  rw [heval]
  refine ⟨?_, hsc, ⟨hr.nextInput.trans hi, ?_, ?_, ?_, hr.outer_eq.trans ho, hr.bounds⟩⟩
  · change 5 * word.length + 37 + tail.time ≤ _
    change tail.time ≤ _ at ht
    simp only [Nat.mul_add] at ht ⊢
    omega
  · change tail.registers work = _
    have h := hr.work_eq
    change tail.registers work = _ at h
    rw [h, hw]
    simp [wheelWord, repClauses, List.range_eq_range', writeValues_append]
  · simpa [positiveRep, clauseBase] using hr.fresh_eq
  · change (tail.registers count).length = _
    have h := hr.count_eq
    change (tail.registers count).length = _ at h
    rw [h, hc]

end Foucaud45946.PositiveExactOne.Stack
