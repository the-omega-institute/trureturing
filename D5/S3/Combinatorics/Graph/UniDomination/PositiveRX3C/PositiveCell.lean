/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveCell
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Cell for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveColumn

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

namespace Foucaud45946.PositiveMachine
open Complexity
open Complexity.StackMachine (set)
open GraphDomination45946.MachinePadding (Unary)
open PositiveExactOne (Formula)
open Block

def cellCost (b : Nat) := successorCost b + 700000*(b+1)^2 + 30000*(b+1)

theorem cellCost_polynomial : PolynomialBound cellCost := by
  have e := PolynomialBound.identity.add (PolynomialBound.constant 1)
  exact (successorCost_polynomial.add (by
    simpa [pow_two] using (PolynomialBound.constant 700000).mul (e.mul e))).add
    ((PolynomialBound.constant 30000).mul e)

attribute [local irreducible] columnTable columnTest

theorem run_cellTest (r : State) (g : Formula) (bound f : Nat)
    (hf : CellFrame r g bound) (hb : PositiveExactOne.Below g (bound+1)) (hg : g.length ≤ bound)
    (h6 : r 6 = Unary f) (h9 : r 9 = Unary (dimension g))
    (h26 : r 26 = []) (h27 : r 27 = []) (h28 : r 28 = [])
    (hlen : f < dimension g * dimension g) :
    Run cellTest r (cell g bound (f/dimension g) (f%dimension g)) r (cellCost bound) := by
  let width := dimension g
  let row := f/width
  let col := f%width
  let b := col/42
  let tag : Fin 42 := ⟨col%42,by omega⟩
  have hwidth : width = 210*(g.length+1) := dimension_eq g
  have hw : 0 < width := by omega
  have e₁ := run_splitCell r f width h6 h9 hw hf.label.scratch23 hf.label.scratch24 h26 h27 h28 hf.clear29
  let s := splitState r row b tag.val
  let t := set s 27 []
  have e₁' : Run splitCell r true s (5*f+6+(row+1)*(8*width+10)+(b+1)*346+91) := e₁
  have hrow : row < width := (Nat.div_lt_iff_lt_mul hw).2 hlen
  have hcol : col < width := Nat.mod_lt f hw
  have hblock : b < 5*(g.length+1) := by unfold b; omega
  have ht : CellFrame t g bound := by
    have h := hf.label
    constructor
    · constructor <;> simp [t,s,splitState,h.data,h.clauses,h.upper,h.bodyBound,
        h.scratch16,h.scratch17,h.scratch18,h.scratch20,h.scratch21,h.scratch22,
        h.scratch23,h.scratch24,h.scratch25]
    · exact hf.slotFuel
    · exact hf.clear1
    · exact hf.clear2
    · exact hf.clear3
    · exact hf.clear4
    · exact hf.clear5
    · exact hf.clear15
    · exact hf.clear19
    · exact hf.clear29
    · exact hf.clear30
    · exact hf.clear31
  have e₂ := run_columnTest t g bound row b tag ht hb hg (by simp [s,t,splitState])
    (by simp [s,t,splitState]) hblock
  have htable := columnTable_index tag
  have e₃ := run_dispatch 27 columnTable s t tag.val (successorCost bound+21000*(bound+1))
    (columnTest tag) htable (by simp [s,splitState]) (cell g bound row (42*b+tag.val)) e₂
  have hco : 42*b+tag.val = col := by change 42*(col/42)+col%42 = col; omega
  rw [hco] at e₃
  let u := set t 26 []
  have e₄ := run_clear t 26
  rw [show t 26 = Unary row by simp [t,s,splitState],List.length_replicate] at e₄
  have e₅ := run_clear u 28
  have ho : set u 28 [] = r := by
    funext j
    by_cases hj : j = 26 <;> by_cases hk : j = 27 <;> by_cases hl : j = 28 <;>
      simp [hj,hk,hl,u,t,s,splitState,StackMachine.set,h26,h27,h28]
  rw [ho,show u 28 = Unary b by simp [u,t,s,splitState],List.length_replicate] at e₅
  have e := e₁'.then (run_afterTest e₃ (e₄.then e₅))
  change Run cellTest r (cell g bound row col) r (cellCost bound)
  apply e.weaken
  have hwd : width ≤ 210*(bound+1) := by omega
  have hh := Nat.mul_le_mul hwd hwd
  have hflat : f ≤ (210*(bound+1))*(210*(bound+1)) := (Nat.le_of_lt hlen).trans hh
  have hm := Nat.mul_le_mul (show row+1 ≤ 210*(bound+1) by omega)
    (show 8*width+10 ≤ 8*(210*(bound+1))+10 by omega)
  have htag := tag.isLt
  unfold cellCost
  nlinarith only [hflat,hm,hblock,hg,htag,hrow,hwd,Nat.zero_le bound,Nat.zero_le (bound^2)]

end Foucaud45946.PositiveMachine
