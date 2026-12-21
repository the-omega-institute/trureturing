/- GID: D5/S0/Computability/BinaryMachine/PositiveExactOne/PositiveExactOneMachine
   generality: G
   mirror-B: D5/B/S0/Computability/BinaryMachine/PositiveExactOne/PositiveExactOneMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: From signed 3-SAT to positive exact-one clauses. -/

import D5.S0.Computability.BinaryMachine.PositiveExactOne.PositiveExactOneWholeWord
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Foucaud45946.PositiveExactOne.Stack

open Complexity
open Complexity.StackMachine (set)

def finishYes : Code :=
  Routine.transfer work input (by decide) >>>
    Routine.prepend input [false] >>>
    Routine.addLength count input scratch (by decide) (by decide) (by decide)

def finishNo : Code := Routine.clear input >>> Routine.prepend input (encode noFormula)

theorem finishNo_eval (r : Registers) :
    finishNo.eval r = ⟨(r input).length + (encode noFormula).length + 3, true,
      set r input (encode noFormula)⟩ := by
  simp [finishNo, Routine.clear, Routine.prepend, seqResult]
  omega

theorem finishYes_eval (r : Registers) (hi : r input = []) (hs : r scratch = []) :
    finishYes.eval r =
      ⟨2 * (r work).length + 5 * (r count).length + 10, true,
        set (set r work []) input (SAT.writeNat (r count).length ++ (r work).reverse)⟩ := by
  let s := set (set r work []) input (r work).reverse
  let t := set s input (false :: s input)
  have htrans : (Routine.transfer work input (by decide)).eval r =
      ⟨2 * (r work).length + 2, true, s⟩ := by
    simp [Routine.transfer, s, hi]
  have hprep : (Routine.prepend input [false]).eval s = ⟨2, true, t⟩ := rfl
  have htc : t count = r count := by
    simp [t, s, show count ≠ input by decide, show count ≠ work by decide]
  have htScratch : t scratch = [] := by
    simp [t, s, show scratch ≠ input by decide, show scratch ≠ work by decide, hs]
  have htSet : set t scratch [] = t := by
    rw [← htScratch, StackWords.set_unchanged]
  have htail : t input = false :: (r work).reverse := by simp [t, s]
  have hadd : (Routine.addLength count input scratch (by decide) (by decide) (by decide)).eval t =
      ⟨5 * (r count).length + 6, true,
        set (set r work []) input (SAT.writeNat (r count).length ++ (r work).reverse)⟩ := by
    simp only [Routine.addLength, htScratch, List.length_nil, Nat.zero_add, htc, htSet, htail]
    simp [t, s, StackParse.writeNat_eq]
  rw [finishYes, Routine.eval_seq, htrans]
  change seqResult ⟨_, true, s⟩ _ = _
  simp only [seqResult, ite_true, Routine.eval_seq, hprep]
  rw [hadd]
  congr 1
  dsimp only
  omega

def prepareBudget (n : Nat) : Nat := n * (30 * n + 111) + 46

def outputBudget (n : Nat) : Nat := (13 + 24 * n) * (4 + 5 * n) + 1

def finishBudget (n : Nat) : Nat := 2 * outputBudget n + 5 * (4 + 5 * n) + n + 128

def stackBudget (n : Nat) : Nat := prepareBudget n + (parseBudget n + 2) + finishBudget n

theorem stackBudget_quadratic (n : Nat) : stackBudget n ≤ powerBound 1024 2 n := by
  have h₁ (a : Nat) : n * (a * n) = a * (n * n) := by
    rw [← Nat.mul_assoc, Nat.mul_comm n a, Nat.mul_assoc]
  have h₂ (a b : Nat) : (a * n) * (b * n) = (a * b) * (n * n) := by
    rw [Nat.mul_assoc, h₁, ← Nat.mul_assoc]
  simp only [stackBudget, prepareBudget, parseBudget, clauseBudget, finishBudget, outputBudget,
    powerBound_eq, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.mul_one]
  simp only [h₁, h₂]
  omega

theorem stackBudget_polynomial : PolynomialBound stackBudget :=
  ⟨1024, 2, stackBudget_quadratic⟩

theorem reducedFormula_clauseBound (word : Word) :
    (reduceFormula word).length ≤ 4 + 5 * word.length := by
  rcases reduceFormula_size word with h | h
  · omega
  · rw [h]
    change 4 ≤ _
    omega

theorem finishYes_spec (word : Word) (ts : List LiteralTriple) (r : Registers)
    (hsel : normalizedWord word = some ts) (hp : Payload word r ts []) :
    let out := finishYes.eval r
    out.time ≤ finishBudget word.length ∧ out.success = true ∧ out.registers input = reduceWord word := by
  have hf : reduceFormula word = build word.length ts := by
    rw [reduceFormula_eq_normalized, hsel]
  have wanted : reduceWord word = SAT.writeNat (r count).length ++ (r work).reverse := by
    rw [reduceWord, hf, hp.work_eq, hp.count_eq]
    simp [encode, SAT.writeList]
  have hw : (r work).length ≤ outputBudget word.length := by
    have h := reduceWord_length word
    rw [wanted, List.length_append] at h
    simp only [List.length_reverse] at h
    unfold outputBudget
    omega
  have hc := reducedFormula_clauseBound word
  rw [hf, ← hp.count_eq] at hc
  rw [finishYes_eval r hp.nextInput hp.scratch_empty]
  refine ⟨?_, rfl, ?_⟩
  · change 2 * (r work).length + 5 * (r count).length + 10 ≤ _
    unfold finishBudget
    omega
  · simpa only [StackMachine.set_same] using wanted.symm

theorem finishNo_spec (word : Word) (r : Registers) (hn : normalizedWord word = none)
    (hi : (r input).length ≤ word.length) :
    let out := finishNo.eval r
    out.time ≤ finishBudget word.length ∧ out.success = true ∧ out.registers input = reduceWord word := by
  rw [finishNo_eval]
  refine ⟨?_, rfl, ?_⟩
  · change (r input).length + (encode noFormula).length + 3 ≤ _
    have hc : (encode noFormula).length = 35 := by decide
    unfold finishBudget
    omega
  · simp only [StackMachine.set_same, reduceWord, reduceFormula_eq_normalized, hn]

def controller : Code :=
  prepareAndEmitReps >>> Routine.choose readWhole finishYes finishNo

theorem controller_spec (word : Word) :
    let out := controller.eval (initRegs word)
    out.time ≤ stackBudget word.length ∧ out.success = true ∧ out.registers input = reduceWord word := by
  obtain ⟨ht, hgood, hpre⟩ := prepareAndEmitReps_spec word
  let pre := prepareAndEmitReps.eval (initRegs word)
  change pre.time ≤ prepareBudget word.length at ht
  change pre.success = true at hgood
  obtain ⟨hp, hinput, hnorm⟩ := readWhole_spec word pre.registers hpre
  let mid := readWhole.eval pre.registers
  change mid.time ≤ _ at hp
  change (mid.registers input).length ≤ word.length at hinput
  let last := (if mid.success then finishYes.eval else finishNo.eval) mid.registers
  have hfinish : last.time ≤ finishBudget word.length ∧ last.success = true ∧
      last.registers input = reduceWord word := by
    cases hn : normalizedWord word with
    | none =>
      have hb : mid.success = false := by simpa only [hn] using hnorm
      simpa only [last, hb, Bool.false_eq_true, ite_false] using finishNo_spec word mid.registers hn hinput
    | some ts =>
      simp only [hn] at hnorm
      obtain ⟨hb, hpay⟩ := hnorm
      change mid.success = true at hb
      simpa only [last, hb, ite_true] using finishYes_spec word ts mid.registers hn hpay
  have he : controller.eval (initRegs word) =
      ⟨pre.time + (mid.time + last.time), last.success, last.registers⟩ := by
    change seqResult pre (Routine.choose readWhole finishYes finishNo).eval = _
    simp only [seqResult, hgood, ite_true]
    rfl
  rw [he]
  refine ⟨?_, hfinish.2⟩
  change pre.time + (mid.time + last.time) ≤ _
  have hf := hfinish.1
  unfold stackBudget
  omega

def machine : StackMachine.Machine := controller.compile

theorem machine_runs (word : Word) :
    ∃ time registers, time ≤ stackBudget word.length ∧
      StackMachine.runInput machine time word = some (true, registers) ∧
      registers 0 = reduceWord word := by
  obtain ⟨ht, hgood, hout⟩ := controller_spec word
  have h := controller.compile_runs (initRegs word)
  rw [hgood] at h
  exact ⟨_, _, ht, h, hout⟩

end Foucaud45946.PositiveExactOne.Stack

namespace Foucaud45946.PositiveExactOne

open Complexity

/-- The finite transducer in the exact single-tape machine model. -/
def transducer : Machine := StackCompile.compile Stack.machine

theorem transducer_runs (word : Word) :
    ∃ time tape, time ≤ StackCompile.budget Stack.machine word.length (Stack.stackBudget word.length) ∧
      runInput transducer time word = some (true, tape) ∧ tape.output = reduceWord word := by
  obtain ⟨fuel, registers, hf, hr, ho⟩ := Stack.machine_runs word
  obtain ⟨time, tape, ht, hrun, hout⟩ := StackCompile.simulate Stack.machine fuel word _ hr
  exact ⟨time, tape, Nat.le_trans ht (StackCompile.budget_mono Stack.machine word.length hf), hrun, hout.trans ho⟩

theorem reduceWord_polyTime : PolyTime reduceWord := by
  obtain ⟨c, k, hpoly⟩ :=
    StackCompile.polynomialBound_budget Stack.machine Stack.stackBudget Stack.stackBudget_polynomial
  refine ⟨transducer, c, k, ?_⟩
  intro word
  obtain ⟨time, tape, ht, hr, ho⟩ := transducer_runs word
  exact ⟨time, tape, Nat.le_trans ht (hpoly word.length), hr, ho⟩

theorem threeSAT_polyRed_positiveExactOne : PolyRed SAT.ThreeSAT language :=
  polyRed_of_polyTime reduceWord_polyTime

end Foucaud45946.PositiveExactOne
