/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveNormalized
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Normalized for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveNormCases

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace Foucaud45946.PositiveMachine
open Complexity
open Complexity.StackMachine (set)
open GraphDomination45946.MachinePadding (Unary)
open PositiveExactOne (Formula)
open Block

theorem normalized_frame (r : State) (i : Nat) (h : r 16 = []) :
    set (set (set (set r 15 (Unary (i%15))) 16 (Unary (i/15))) 15 []) 16 [] =
      set r 15 [] := by
  funext j
  by_cases h15 : j = 15 <;> by_cases h16 : j = 16 <;>
    simp_all [StackMachine.set]

theorem labelFrame_set15 (r : State) (g : Formula) (b : Nat) (w : Word)
    (hf : LabelFrame r g b) : LabelFrame (set r 15 w) g b := by
  constructor <;> simp [hf.data,hf.clauses,hf.upper,hf.bodyBound,hf.scratch16,hf.scratch17,
    hf.scratch18,hf.scratch20,hf.scratch21,hf.scratch22,hf.scratch23,hf.scratch24,hf.scratch25]

theorem normTable_index (i : Nat) (hi : i < 15) : normTable[i]? = some (normCase (tagAt i)) := by
  rw [normTable,List.getElem?_ofFn,dite_eq_left hi]

attribute [local irreducible] normTable normCase normOrig normPrime normDummy

theorem run_normalizeLabel (r : State) (g : Formula) (bound i : Nat)
    (hf : LabelFrame r g bound) (hi : r 15 = Unary i) (hr : i < 15*(g.length+1))
    (ho : (r 19).length ≤ 10*(bound+1)) :
    Run normalizeLabel r true
      (set (set r 15 []) 19 (Unary (labelAt g bound i))) (labelCost bound) := by
  have ec := run_constantDiv args![15,17,16,24,25] r i 15 hi hf.scratch17 hf.scratch16 hf.scratch24 (by decide)
  let s := set (set r 15 (Unary (i%15))) 16 (Unary (i/15))
  have a0 : operands args![15,17,16,24,25] 0 = 15 := rfl
  have a2 : operands args![15,17,16,24,25] 2 = 16 := rfl
  rw [a0,a2] at ec
  have ec' : Run (constantDiv args![15,17,16,24,25] 15) r true s ((i/15+1)*130+37) := ec
  let t := set s 15 []
  have eo : set t 16 [] = set r 15 [] := normalized_frame r i hf.scratch16
  have ht : LabelFrame (set t 16 []) g bound := eo ▸ labelFrame_set15 r g bound [] hf
  have e := run_normCase t g bound (i/15) (tagAt (i%15)) ht (by simp [t,s])
    (tagAt_lt _) (by omega) (by simpa [t,s] using ho)
  rw [eo] at e
  have hmod : i%15 < 15 := Nat.mod_lt _ (by decide)
  have hTable := normTable_index (i%15) hmod
  have ed := run_dispatch 15 normTable s (set (set r 15 []) 19 (Unary (labelAt g bound i)))
    (i%15) ((bound+1)*(3*bound+7)+100*(bound+1)) (normCase (tagAt (i%15))) hTable
    (StackMachine.set_other _ (by decide : (15 : Reg) ≠ 16) _) true e
  have en := ec'.then ed
  have hlen : g.length ≤ bound := by
    have hh := count_le_body (fields g)
    rw [fields_length] at hh
    have := hf.bodyBound
    omega
  unfold labelCost
  unfold normalizeLabel
  apply en.weaken
  omega

end Foucaud45946.PositiveMachine
