/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveRX3CMachine
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveRX3CMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: From positive exact-one clauses to regular exact cover. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveInput
import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveCell

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Foucaud45946.PositiveMachine
open Complexity StackProgram
open Complexity.StackMachine (set)
open GraphDomination45946.MachinePadding (Unary cellsFrom)
open PositiveExactOne (Formula)
open Block

def flatCell (g : Formula) (b k : Nat) : Bool :=
  cell g b (k/dimension g) (k%dimension g)

theorem flat_payload (g : Formula) (b : Nat) (hb : PositiveExactOne.Below g (b+1)) :
    (Positive.toRX3C (indexed g b)).encode =
    Unary (Positive.parameter g.length) ++ false ::
      cellsFrom (flatCell g b) 0 (dimension g * dimension g) := by
  unfold Instance.encode cellsFrom
  congr 2
  apply congrArg List.ofFn
  funext k
  let n := dimension g
  let pair := finProdFinEquiv.symm k
  have hk := Positive.payloadIndex_val pair.1 pair.2
  rw [Equiv.apply_symm_apply] at hk
  have hn : 0 < n := by rw [show n = dimension g by rfl, dimension_eq]; omega
  have hn₂ : pair.2.val < n := pair.2.isLt
  change k.val = n*pair.1.val+pair.2.val at hk
  have eqMod : k.val%n = pair.2.val := by
    rw [hk,Nat.mul_add_mod,Nat.mod_eq_of_lt hn₂]
  have eqDiv : k.val/n = pair.1.val := by
    rw [hk,Nat.mul_add_div hn,Nat.div_eq_of_lt hn₂, Nat.add_zero]
  change (Positive.toRX3C (indexed g b)).bits pair.1 pair.2 = flatCell g b (0+k.val)
  unfold flatCell
  rw [Nat.zero_add]
  change _ = cell g b (k.val/n) (k.val%n)
  rw [eqDiv,eqMod]
  exact (cell_eq g b hb pair.1 pair.2).symm

def emitValid : Block :=
  layout >>>₂ emitCells cellTest >>>₂ finishEmission

def degreeWidth (b : Nat) := 210*(b+1)
def payloadBound (b : Nat) := degreeWidth b * degreeWidth b
def emitCost (b : Nat) :=
  layoutCost b + payloadBound b*(cellCost b+7)+2*degreeWidth b+10

theorem emitCost_polynomial : PolynomialBound emitCost := by
  have a := (PolynomialBound.constant 210).mul
    (PolynomialBound.identity.add (PolynomialBound.constant 1))
  exact (((layoutCost_polynomial.add ((a.mul a).mul
    (cellCost_polynomial.add (PolynomialBound.constant 7)))).add
    ((PolynomialBound.constant 2).mul a)).add (PolynomialBound.constant 10))

theorem run_emitValid (w : Word) (g : Formula) (hw : w = PositiveExactOne.encode g) :
    ∃ out, Run emitValid (inputFrame w g) true out (emitCost w.length) ∧
      out 0 = Positive.toRX3CWord (indexed g w.length) := by
  have hg : g.length ≤ w.length := hw ▸ (encode_bounds g).1
  have hb : PositiveExactOne.Below g (w.length+1) := hw ▸ (encode_bounds g).2
  have hl : (fieldWords (fields g)).length ≤ w.length := hw ▸ body_length_le g
  let r := layoutState w g
  let n := dimension g
  let f := flatCell g w.length
  let data := cellsFrom f 0 (n*n)
  have e₁ := run_layout w g hg
  have e₂ := run_emitCells cellTest r f 0 (n*n) (cellCost w.length) []
    (by
      intro i count acc _ hi
      let s := emissionState r i count acc
      have hframe : CellFrame s g w.length := by
        constructor
        · constructor <;> simp [s,r,emissionState,layoutState,inputFrame,start,hl]
        all_goals simp [s,r,emissionState,layoutState,inputFrame,start]
      exact run_cellTest s g w.length i hframe hb hg
        (by simp [s,emissionState]) (by simp [s,r,emissionState,layoutState])
        (by simp [s,r,emissionState,layoutState,inputFrame,start])
        (by simp [s,r,emissionState,layoutState,inputFrame,start])
        (by simp [s,r,emissionState,layoutState,inputFrame,start]) (by simpa [n] using hi))
  simp only [Nat.zero_add,List.append_nil] at e₂
  let s := emissionState r (n*n) 0 data.reverse
  obtain ⟨out,e₃,he⟩ := run_finishEmission s (Positive.parameter g.length) data
    (by simp [s,r,emissionState,layoutState]) rfl
  have hzero : s 0 = [] := by simp [s,r,emissionState,layoutState,inputFrame,start]
  have hdata : data.length = n*n := List.length_ofFn
  rw [hzero,List.length_nil,Nat.zero_add,hdata] at e₃
  have e := e₁.then (e₂.then e₃)
  refine ⟨out,(show Run emitValid _ true out _ from e).weaken ?_,?_⟩
  · have hwidth : n ≤ degreeWidth w.length := by rw [show n = dimension g by rfl,dimension_eq,degreeWidth]; omega
    have hP : Positive.parameter g.length ≤ degreeWidth w.length := by
      rw [Positive.parameter_eq,degreeWidth]
      omega
    have hn : n*n ≤ payloadBound w.length := Nat.mul_le_mul hwidth hwidth
    have hmul := Nat.mul_le_mul_right (cellCost w.length+7) hn
    unfold emitCost
    rw [Nat.mul_add (n*n) (cellCost w.length) 5] at *
    rw [Nat.mul_add (n*n) (cellCost w.length) 7] at hmul
    rw [Nat.mul_add (payloadBound w.length) (cellCost w.length) 7] at hmul ⊢
    omega
  · rw [he]
    exact (flat_payload g w.length hb).symm

theorem step_length {k : Nat} {L : Type} (p : Program k L) (q q' : L)
    (r s : Complexity.StackMachine.Registers k) (j : Fin (k+1))
    (h : StackProgram.step p q r = .inr (q',s)) : (s j).length ≤ (r j).length+1 := by
  cases he : p.code q <;> simp [StackProgram.step,he] at h
  · obtain ⟨_,rfl⟩ := h
    omega
  · rename_i dst bit lab
    obtain ⟨_,rfl⟩ := h
    by_cases hh : j = dst <;> simp [hh]
  · rename_i dst emp z o
    obtain ⟨_,rfl⟩ := h
    by_cases hh : j = dst
    · simp [hh]
      omega
    · simp [hh]
  · obtain ⟨_,rfl⟩ := h
    omega

theorem exec_length {k : Nat} {L : Type} (p : Program k L) {q : L}
    {r : Complexity.StackMachine.Registers k} {time : Nat}
    {o : Bool × Complexity.StackMachine.Registers k}
    (e : Exec p q r time o) (j : Fin (k+1)) : (o.2 j).length ≤ (r j).length+time := by
  induction e with
  | halt h =>
    rename_i q r o
    have he : r = o.2 := by
      cases hh : p.code q <;> simp [StackProgram.step,hh] at h
      exact congrArg Prod.snd h
    rw [← he]
    omega
  | next h _ ih =>
    have e := step_length p _ _ _ _ j h
    omega

def reduceProgram : Block := choose prepareInput emitValid (write 0 noWord)

def reduceCost (b : Nat) := 2*inputCost b+emitCost b+b+42

theorem reduceCost_polynomial : PolynomialBound reduceCost :=
  ((((PolynomialBound.constant 2).mul inputCost_polynomial).add
      emitCost_polynomial).add PolynomialBound.identity).add (PolynomialBound.constant 42)

theorem parsedInput_canonical {w : Word} {g : Formula} (h : parsedInput w = some g) :
    w = PositiveExactOne.encode g := by
  rw [parsedInput_eq] at h
  cases hd : PositiveExactOne.decode w with
  | none => simp [hd] at h
  | some v =>
    by_cases hv : v.all (fun t => decide t.Distinct) = true
    · have he : v = g := by simpa [-List.all_eq_true,hd,hv] using h
      exact (PositiveExactOne.decode_eq_some_iff w g).mp (he ▸ hd)
    · simp [-List.all_eq_true,hd,Bool.eq_false_iff.mpr hv] at h

theorem run_reduceProgram (w : Word) :
    ∃ out, Run reduceProgram (start w) true out (reduceCost w.length) ∧ out 0 = reduce w := by
  obtain ⟨r,e,hr⟩ := run_prepareInput w
  rw [reduce_parsed]
  cases h : parsedInput w with
  | none =>
    rw [h] at e
    change Run prepareInput (start w) false r (inputCost w.length) at e
    have hl : (r 0).length ≤ w.length+inputCost w.length := by
      obtain ⟨t,ht,he⟩ := e
      have hl := exec_length prepareInput.program he 0
      change (r 0).length ≤ w.length+t at hl
      omega
    let out := set r 0 noWord
    have ee := e.onFalse (a := emitValid) (run_write r 0 noWord)
    have hn : noWord.length = 39 := by
      simp only [noWord,Instance.encode,List.length_append,List.length_replicate,List.length_cons,List.length_ofFn]
    rw [hn] at ee
    exact ⟨out,ee.weaken (by unfold reduceCost; omega),by simp [out]⟩
  | some g =>
    rw [hr g h,h] at e
    change Run prepareInput (start w) true (inputFrame w g) (inputCost w.length) at e
    obtain ⟨out,ee,hh⟩ := run_emitValid w g (parsedInput_canonical h)
    exact ⟨out,(e.onTrue (b := write 0 noWord) ee).weaken (by unfold reduceCost; omega),hh⟩

def compileBlock (p : Block) : StackMachine.Machine := compile p.program p.encoding

theorem runInput_compileBlock (p : Block) (w : Word) (time : Nat) (out : State)
    (e : Exec p.program p.program.start (start w) time (true,out)) :
    StackMachine.runInput (compileBlock p) time w = some (true,out) :=
  compile_exec p.encoding e

def stackTransducer : StackMachine.Machine := compileBlock reduceProgram

/-- The reduction compiled to the original finite binary tape machine. -/
def binaryTransducer : Complexity.Machine := StackCompile.compile stackTransducer

def binaryCost (n : Nat) : Nat := StackCompile.budget stackTransducer n (reduceCost n)

theorem binaryCost_polynomial : PolynomialBound binaryCost :=
  StackCompile.polynomialBound_budget stackTransducer reduceCost reduceCost_polynomial

/-- On every input word, the accepting run produces the exact reduction word
on the output tape within the stated bound on primitive binary instructions. -/
theorem run_binaryTransducer (w : Word) :
    ∃ time tape, time ≤ binaryCost w.length ∧
      Complexity.runInput binaryTransducer time w = some (true, tape) ∧ tape.output = reduce w := by
  obtain ⟨out,⟨steps,hs,he⟩,ho⟩ := run_reduceProgram w
  have hr : StackMachine.runInput stackTransducer steps w = some (true,out) :=
    runInput_compileBlock reduceProgram w steps out he
  obtain ⟨time,tape,ht,run,output⟩ := StackCompile.simulate stackTransducer steps w (true,out) hr
  exact ⟨time,tape,ht.trans (StackCompile.budget_mono stackTransducer w.length hs),run,output.trans ho⟩

theorem positiveToRX3C_polyTime : PolyTime reduce := by
  obtain ⟨c,k,h⟩ := binaryCost_polynomial
  refine ⟨binaryTransducer,c,k,?_⟩
  intro w
  obtain ⟨steps,tape,hs,hr,ho⟩ := run_binaryTransducer w
  exact ⟨steps,tape,hs.trans (h w.length),hr,ho⟩

theorem positiveToRX3C_polyRed : PolyRed PositiveExactOne.language rx3cLanguage :=
  polyRed_of_time positiveToRX3C_polyTime

theorem positiveToPacking_polyRed :
    PolyRed PositiveExactOne.language (GraphDomination45946.thresholdLanguage 4 1) :=
  positiveToRX3C_polyRed.trans Machine.rx3cToPacking_polyRed

end Foucaud45946.PositiveMachine
