/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveColumn
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Column for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveRightCell
import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveLayoutMachine

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

namespace Foucaud45946.PositiveMachine
open Complexity
open Complexity.StackMachine (set)
open GraphDomination45946.MachinePadding (Unary)
open PositiveExactOne (Formula)
open Block

def zeroRow (tag : Fin 42) : Block :=
  if tag.val < 3 then rightRow tag.val else localRow (localOffset tag 0)

def columnTest (tag : Fin 42) : Block :=
  either (either (zeroRow tag) (localRow (localOffset tag 1))) (localRow (localOffset tag 2))

def columnTable : List Block := List.ofFn columnTest

def cellTest : Block :=
  splitCell >>>₂ afterTest (dispatch 27 columnTable) (clear 26 >>>₂ clear 28)

theorem localOffset_lt (tag : Fin 42) (k : Fin 3) : localOffset tag k < 42 := by
  unfold localOffset
  split
  · have := k.isLt
    rename_i s _
    have := s.isLt
    omega
  · exact (Positive.rowTagNumber _).isLt

theorem rowAddress_at (g : Formula) (b block : Nat) (tag : Fin 42) (k : Fin 3) :
    rowAddress g b (42*block+tag.val) k =
      if tag.val < 3 ∧ k = 0 then rewiredAddress g b block tag.val
      else 42*block+localOffset tag k := by
  have he : (42*block+tag.val)/42 = block := by have := tag.isLt; omega
  have hf : (42*block+tag.val)%42 = tag.val := by have := tag.isLt; omega
  have hv : (⟨(42*block+tag.val)%42, by omega⟩ : Fin 42) = tag := Fin.ext hf
  simp only [rowAddress,he,hv,Fin.val_mk,hf,rewiredAddress]

theorem run_columnTest (r : State) (g : Formula) (bound i block : Nat) (tag : Fin 42)
    (hf : CellFrame r g bound) (hB : PositiveExactOne.Below g (bound+1))
    (hg : g.length ≤ bound) (h26 : r 26 = Unary i) (h28 : r 28 = Unary block)
    (hbl : block < 5*(g.length+1)) :
    Run (columnTest tag) r (cell g bound i (42*block+tag.val)) r
      (successorCost bound+21000*(bound+1)) := by
  have localRun (k : Fin 3) : Run (localRow (localOffset tag k)) r
      (decide (i = 42*block+localOffset tag k)) r (6000*(bound+1)) :=
    run_localRow r i block _ bound h26 h28 hf.clear29 hf.clear31 hf.label.scratch17
      hf.label.scratch23 hf.label.scratch24 hf.label.scratch25 (by omega) (localOffset_lt tag k)
  have e₁ := localRun 1
  have e₂ := localRun 2
  have e₀ : Run (zeroRow tag) r (decide (i = rowAddress g bound (42*block+tag.val) 0)) r
      (successorCost bound+8000*(bound+1)) := by
    rw [rowAddress_at]
    by_cases htag : tag.val < 3
    · simpa [zeroRow,htag] using run_rightRow r g bound i block tag.val hf hB hg h26 h28 hbl htag
    · simpa [zeroRow,htag] using (localRun 0).weaken
        (show 6000*(bound+1) ≤ successorCost bound+8000*(bound+1) by omega)
  have e := run_either (run_either e₀ e₁) e₂
  have h₁ : rowAddress g bound (42*block+tag.val) 1 = 42*block+localOffset tag 1 := by
    rw [rowAddress_at]
    simp
  have h₂ : rowAddress g bound (42*block+tag.val) 2 = 42*block+localOffset tag 2 := by
    rw [rowAddress_at]
    simp
  unfold columnTest cell
  rw [h₁,h₂]
  simp only [beq_eq_decide]
  exact e.weaken (by omega)

theorem columnTable_index (tag : Fin 42) :
    columnTable[tag.val]? = some (columnTest tag) := by
  rw [columnTable,List.getElem?_ofFn,dite_eq_left tag.isLt]

end Foucaud45946.PositiveMachine
