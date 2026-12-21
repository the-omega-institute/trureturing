/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveRightCell
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Right Cell for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveCellPrimitives
import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveSuccessor

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Foucaud45946.PositiveMachine
open Complexity
open Complexity.StackMachine (set)
open GraphDomination45946.MachinePadding (Unary)
open PositiveExactOne (Formula)
open Block

structure CellFrame (r : State) (g : Formula) (bound : Nat) : Prop where
  label : LabelFrame r g bound
  slotFuel : r 14 = Unary (slotCount g)
  clear1 : r 1 = []
  clear2 : r 2 = []
  clear3 : r 3 = []
  clear4 : r 4 = []
  clear5 : r 5 = []
  clear15 : r 15 = []
  clear19 : r 19 = []
  clear29 : r 29 = []
  clear30 : r 30 = []
  clear31 : r 31 = []

def rewiredAddress (g : Formula) (bound block tag : Nat) : Nat :=
  let dest := successor g bound (3*block+tag)
  42*(dest/3)+dest%3

def makeQuery (tag : Nat) : Block :=
  copy 28 29 23 >>>₂ affine args![17,29,1,24,25] 3 tag

theorem run_makeQuery (r : State) (g : Formula) (bound block tag : Nat)
    (hf : CellFrame r g bound) (h28 : r 28 = Unary block) :
    Run (makeQuery tag) r true (set r 1 (Unary (3*block+tag))) (35*block+tag+22) := by
  let s := set r 29 (Unary block)
  have e₁ : Run (copy 28 29 23) r true s (5*block+6) := by
    simpa [s,h28,hf.clear29] using run_copy r 28 29 23 (by decide) (by decide) (by decide) hf.label.scratch23
  have e₂ := run_affine args![17,29,1,24,25] s block 3 tag
    (by change s 29 = _; simp [s]) (by change s 17 = []; simp [s,hf.label.scratch17])
    (by change s 24 = []; simp [s,hf.label.scratch24])
    (by change s 25 = []; simp [s,hf.label.scratch25])
  have h₁ : operands args![17,29,1,24,25] 1 = 29 := rfl
  have h₂ : operands args![17,29,1,24,25] 2 = 1 := rfl
  have he : set s 29 [] = r := by simp [s,← hf.clear29]
  rw [h₁,h₂,he,show s 1 = [] by simp [s,hf.clear1],List.length_nil,Nat.zero_add] at e₂
  rw [show tag+block*3 = 3*block+tag by omega] at e₂
  exact (e₁.then e₂).weaken (by omega)

def convertQuery : Block :=
  constantDiv args![3,29,30,24,25] 3 >>>₂ affine args![17,30,31,24,25] 42 0 >>>₂ transfer 3 31

theorem run_convertQuery (r : State) (x : Nat)
    (h3 : r 3 = Unary x) (h17 : r 17 = []) (h24 : r 24 = []) (h25 : r 25 = [])
    (h29 : r 29 = []) (h30 : r 30 = []) (h31 : r 31 = []) :
    Run convertQuery r true (set (set r 3 []) 31 (Unary (42*(x/3)+x%3)))
      (340*(x/3+1)+2*(x%3)) := by
  let s := set (set r 3 (Unary (x%3))) 30 (Unary (x/3))
  let t := set (set r 3 (Unary (x%3))) 31 (Unary (42*(x/3)))
  have e₁ := run_constantDiv args![3,29,30,24,25] r x 3 h3 h29 h30 h24 (by decide)
  have h₀ : operands args![3,29,30,24,25] 0 = 3 := rfl
  have h₂ : operands args![3,29,30,24,25] 2 = 30 := rfl
  rw [h₀,h₂] at e₁
  have e₂ := run_affine args![17,30,31,24,25] s (x/3) 42 0
    (by change s 30 = _; simp [s]) (by change s 17 = []; simp [s,h17])
    (by change s 24 = []; simp [s,h24]) (by change s 25 = []; simp [s,h25])
  have h₁ : operands args![17,30,31,24,25] 1 = 30 := rfl
  have h₂' : operands args![17,30,31,24,25] 2 = 31 := rfl
  have ex : set s 30 [] = set r 3 (Unary (x%3)) := by
    have hh : (set r 3 (Unary (x%3))) 30 = [] := by simp [h30]
    have e : set (set r 3 (Unary (x%3))) 30 [] = set r 3 (Unary (x%3)) :=
      hh ▸ StackWords.set_unchanged _ _
    simpa [s] using e
  rw [h₁,h₂',ex,show s 31 = [] by simp [s,h31],List.length_nil,Nat.zero_add] at e₂
  rw [Nat.zero_add, Nat.mul_comm (x/3) 42] at e₂
  have e₃ := run_transfer t 3 31 (by decide)
  have eo : set t 3 [] = set (set r 3 []) 31 (Unary (42*(x/3))) := by
    funext j
    by_cases h₃ : j = 3 <;> by_cases h₃₁ : j = 31 <;> simp_all [t,StackMachine.set]
  simp only [eo,show t 3 = Unary (x%3) by simp [t],show t 31 = Unary (42*(x/3)) by simp [t],
    List.reverse_replicate,List.replicate_append_replicate,List.length_replicate,StackWords.set_overwrite,
    show x%3+42*(x/3)=42*(x/3)+x%3 by omega] at e₃
  exact (e₁.then (e₂.then e₃)).weaken (by omega)

def rightRow (tag : Nat) : Block :=
  makeQuery tag >>>₂ advance >>>₂ convertQuery >>>₂ afterTest equalRow (clear 1 >>>₂ clear 31)

theorem successor_lt (g : Formula) (bound src : Nat) (h : src < slotCount g)
    (hb : PositiveExactOne.Below g (bound+1)) : successor g bound src < slotCount g := by
  let s : Fin (((g.length+1)*5)*3) := ⟨src, by unfold slotCount at h; omega⟩
  have hs := (Positive.scanNext (Positive.slotLabel (Positive.normalize (indexed g bound))) s).isLt
  rw [← successor_eq g bound hb s] at hs
  change successor g bound src < _ at hs
  unfold slotCount
  omega

theorem run_rightRow (r : State) (g : Formula) (bound i block tag : Nat)
    (hf : CellFrame r g bound) (hb : PositiveExactOne.Below g (bound+1))
    (hg : g.length ≤ bound) (h26 : r 26 = Unary i) (h28 : r 28 = Unary block)
    (hblock : block < 5*(g.length+1)) (htag : tag < 3) :
    Run (rightRow tag) r (decide (i = rewiredAddress g bound block tag)) r
      (successorCost bound+8000*(bound+1)) := by
  let src := 3*block+tag
  let dst := successor g bound src
  let addr := 42*(dst/3)+dst%3
  let s := set r 1 (Unary src)
  let t := set s 3 (Unary dst)
  let u := set s 31 (Unary addr)
  have e₁ := run_makeQuery r g bound block tag hf h28
  have hs : src < slotCount g := by unfold src slotCount; omega
  have hlabel : LabelFrame s g bound := by
    have h := hf.label
    constructor <;> simp [s,h.data,h.clauses,h.upper,h.bodyBound,h.scratch16,h.scratch17,h.scratch18,
      h.scratch20,h.scratch21,h.scratch22,h.scratch23,h.scratch24,h.scratch25]
  have e₂ : Run advance s true t (successorCost bound) :=
    run_advance s g bound src hlabel hb hg hs (by simp [s]) (by simp [s,hf.slotFuel])
      (by simp [s,hf.clear2]) (by simp [s,hf.clear3]) (by simp [s,hf.clear4])
      (by simp [s,hf.clear5]) (by simp [s,hf.clear15]) (by simp [s,hf.clear19])
  have e₃ := run_convertQuery t dst (by simp [t]) (by simp [s,t,hf.label.scratch17])
    (by simp [s,t,hf.label.scratch24]) (by simp [s,t,hf.label.scratch25])
    (by simp [s,t,hf.clear29]) (by simp [s,t,hf.clear30]) (by simp [s,t,hf.clear31])
  have et : set t 3 [] = s := by
    have h₃ : s 3 = [] := by simp [s,hf.clear3]
    simp [t,← h₃]
  rw [et] at e₃
  have e₄ := run_equalRow u i addr (by simp [u,s,h26]) (by simp [u]) (by simp [u,s,hf.label.scratch24])
  let v := set r 31 (Unary addr)
  have uv : set u 1 [] = v := by
    funext j
    by_cases h₁ : j = 1 <;> by_cases h₃₁ : j = 31 <;> simp_all [u,v,s,hf.clear1,StackMachine.set]
  have e₅ := run_clear u 1
  rw [uv,show u 1 = Unary src by simp [u,s],List.length_replicate] at e₅
  have e₆ := run_clear v 31
  have eback : set v 31 [] = r := by simp [v,← hf.clear31]
  rw [eback,show v 31 = Unary addr by simp [v],List.length_replicate] at e₆
  have e := e₁.then (e₂.then (e₃.then (run_afterTest e₄ (e₅.then e₆))))
  have hdst : dst < slotCount g := successor_lt g bound src hs hb
  have hadr : addr = rewiredAddress g bound block tag := rfl
  have hm := Nat.min_le_right i addr
  have hB : slotCount g ≤ 15*(bound+1) := by unfold slotCount; omega
  change Run (rightRow tag) r (decide (i = addr)) r _
  refine (show Run _ _ _ _ _ from e).weaken ?_
  unfold addr
  omega

end Foucaud45946.PositiveMachine
