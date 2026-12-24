/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/LowerBound
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine.fbw_exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/LowerBound.lowerBound
   digest: Use the exceptional root to rule out ordinary forcing through order eight. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Projection
import D5.S3.Combinatorics.Graph.Coloring.YoshidaRamseyBounds

/-! Use the exceptional root to rule out ordinary forcing through order eight. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open SimpleGraph YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaRamseyBounds YoshidaTargetRamsey YoshidaSeven.ChainWitness

private def avoidMask : Nat := catalog8 exceptionalIndex

set_option exponentiation.threshold 16384 in
private theorem avoidMask_graph6 : avoidMask = graph6Mask 8 "G??F~w" := rfl

private theorem avoidMask_cross (a b : Fin 8) (hne : a ≠ b) :
    packedColoring 8 avoidMask s(a,b) = true ↔
      (a.val < 6 ∧ 6 ≤ b.val) ∨ (6 ≤ a.val ∧ b.val < 6) := by
  rw [avoidMask_graph6]
  decide +revert

private theorem three_large_impossible (a b c : Fin 8)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : 6 ≤ a.val) (hb : 6 ≤ b.val) (hc : 6 ≤ c.val) : False := by
  have ab' : a.val ≠ b.val := fun h => ab (Fin.ext h)
  have ac' : a.val ≠ c.val := fun h => ac (Fin.ext h)
  have bc' : b.val ≠ c.val := fun h => bc (Fin.ext h)
  have ha' := a.isLt
  have hb' := b.isLt
  have hc' := c.isLt
  omega

private theorem noMonoRed (f : Fin 7 ↪ Fin 8)
    (h : ∀ i, packedColoring 8 avoidMask (placed targetEdges f i) = true) : False := by
  have cross (i : Fin 6) := (avoidMask_cross _ _ (f.injective.ne (target_ne i))).mp (h i)
  have edge05 : (f 0).val < 6 ∧ 6 ≤ (f 5).val ∨ 6 ≤ (f 0).val ∧ (f 5).val < 6 := cross 0
  have edge15 : (f 1).val < 6 ∧ 6 ≤ (f 5).val ∨ 6 ≤ (f 1).val ∧ (f 5).val < 6 := cross 1
  have edge26 : (f 2).val < 6 ∧ 6 ≤ (f 6).val ∨ 6 ≤ (f 2).val ∧ (f 6).val < 6 := cross 2
  have edge36 : (f 3).val < 6 ∧ 6 ≤ (f 6).val ∨ 6 ≤ (f 3).val ∧ (f 6).val < 6 := cross 3
  have edge46 : (f 4).val < 6 ∧ 6 ≤ (f 6).val ∨ 6 ≤ (f 4).val ∧ (f 6).val < 6 := cross 4
  have edge56 : (f 5).val < 6 ∧ 6 ≤ (f 6).val ∨ 6 ≤ (f 5).val ∧ (f 6).val < 6 := cross 5
  have center5 : 6 ≤ (f 5).val := by
    by_contra h5
    apply three_large_impossible (f 0) (f 1) (f 6) <;> first
      | exact f.injective.ne (by decide)
      | omega
  have center6 : 6 ≤ (f 6).val := by
    by_contra h6
    apply three_large_impossible (f 2) (f 3) (f 4) <;> first
      | exact f.injective.ne (by decide)
      | omega
  omega

private theorem noMonoBlue (f : Fin 7 ↪ Fin 8)
    (h : ∀ i, packedColoring 8 avoidMask (placed targetEdges f i) = false) : False := by
  have same (i : Fin 6) :
      (f (targetEdges i).1).val < 6 ↔ (f (targetEdges i).2).val < 6 := by
    have hc := avoidMask_cross _ _ (f.injective.ne (target_ne i))
    change packedColoring 8 avoidMask (placed targetEdges f i) = true ↔ _ at hc
    rw [h i] at hc
    simp only [Bool.false_eq_true, false_iff] at hc
    omega
  have edge05 : (f 0).val < 6 ↔ (f 5).val < 6 := same 0
  have edge15 : (f 1).val < 6 ↔ (f 5).val < 6 := same 1
  have edge26 : (f 2).val < 6 ↔ (f 6).val < 6 := same 2
  have edge36 : (f 3).val < 6 ↔ (f 6).val < 6 := same 3
  have edge46 : (f 4).val < 6 ↔ (f 6).val < 6 := same 4
  have edge56 : (f 5).val < 6 ↔ (f 6).val < 6 := same 5
  by_cases hs : (f 5).val < 6
  · have small (v : Fin 7) : (f v).val < 6 := by
      fin_cases v
      · exact edge05.mpr hs
      · exact edge15.mpr hs
      · exact edge26.mpr (edge56.mp hs)
      · exact edge36.mpr (edge56.mp hs)
      · exact edge46.mpr (edge56.mp hs)
      · exact hs
      · exact edge56.mp hs
    let g (v : Fin 7) : Fin 6 := ⟨(f v).val, small v⟩
    have hg : Function.Injective g :=
      fun _ _ e => f.injective (Fin.ext (congrArg (fun a : Fin 6 => a.val) e))
    have hc := Fintype.card_le_of_injective g hg
    simp at hc
  · apply three_large_impossible (f 0) (f 1) (f 5) <;> first
      | exact f.injective.ne (by decide)
      | omega

private theorem avoider_noMono (f : Fin 7 ↪ Fin 8) (b : Bool) :
    ¬ (∀ i, packedColoring 8 avoidMask (placed targetEdges f i) = b) := by
  cases b
  · exact noMonoBlue f
  · exact noMonoRed f

/-- The exceptional root and its restrictions avoid every ordinary monochromatic copy. -/
theorem lowerBound {n : Nat} (hn : n ≤ 8) : ¬ OrdinaryForces target n :=
  lower_of_avoider target_ne (packedColoring 8 avoidMask) avoider_noMono hn

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 176

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
