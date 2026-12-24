/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/LineProducts
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Combine the line capacities and special-neighbor corrections. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.ChoiceBound
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.ExceptionalLoss
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Defect

open scoped BigOperators
open D5.S3.Combinatorics.CrosswordRookCounts

open private mem_transposeGrid transpose_ordinaryRow transpose_ordinaryCol from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.SingleBlackColumn

open private acrossWordCols_disjoint mem_acrossLineWords singleRowAt_spec from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.WordGeometry

open private acrossCapacity_other from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.ChoiceBound

open private exceptional_capacity_product from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.ExceptionalLoss

open private mem_goodRows from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Defect

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
variable {n : ℕ} {W : Finset (Cell n)}

private theorem ordinary_capacity_sum (W : Finset (Cell n)) (i : Fin n) :
    ∑ w ∈ acrossLineWords W i, (acrossOrdinary w).card ≤ n := by
  classical
  have hd : (↑(acrossLineWords W i) : Set (AcrossWords W)).PairwiseDisjoint acrossOrdinary := by
    intro w hw v hv hne
    exact (acrossWordCols_disjoint ((mem_acrossLineWords.mp hw).trans
      (mem_acrossLineWords.mp hv).symm) hne).mono
      Finset.inter_subset_left Finset.inter_subset_left
  rw [← Finset.card_biUnion hd]
  exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)

private theorem acrossDegree_le_cols (w : AcrossWords W) :
    intersectionDegree Finset.univ acrossEndpoint w ≤ ((ordinaryCols W)ᶜ).card := by
  classical
  unfold intersectionDegree
  apply Finset.card_le_card_of_injOn (fun e : IntersectionCells W => e.val.2)
  · intro e _
    simpa using e.property.2.2
  · intro a ha b hb he
    have ha' : acrossEndpoint a = w := (Finset.mem_filter.mp ha).2
    have hb' : acrossEndpoint b = w := (Finset.mem_filter.mp hb).2
    exact Subtype.ext (Prod.ext (congrArg acrossLine (ha'.trans hb'.symm)) he)

private theorem capacity_on_exceptional_row (w : AcrossWords W)
    (hi : acrossLine w ∉ goodRows W) :
    acrossCapacity W w = max ((n : ℝ) / 16) (acrossOrdinary w).card := by
  apply acrossCapacity_other w
  · rintro ⟨j, rfl⟩
    exact hi (mem_goodRows.mpr ⟨_, singleRowAt_spec j⟩)
  · rintro ⟨j, rfl⟩
    exact hi (mem_goodRows.mpr ⟨_, singleRowAt_spec j.rev⟩)

/-- The exceptional horizontal line bound for the actual capacities and degrees. -/
private theorem exceptional_row_product (i : Fin n) (hi : i ∉ goodRows W) {k : ℕ}
    (hn : 0 < n) (hsparse : 256 * k ≤ n) (hc : ((ordinaryCols W)ᶜ).card ≤ k) :
    let Q := (n : ℝ) * Real.exp (64 * k / n)
    let p := (acrossLineWords W i).card
    (∏ w ∈ acrossLineWords W i,
      Real.sqrt (acrossCapacity W w ^ 2 + Q * intersectionDegree Finset.univ acrossEndpoint w)) ≤
      (n : ℝ) ^ p * lineLoss p * Real.exp (256 * (p : ℝ) * k / n) := by
  dsimp only
  have hcap (w : AcrossWords W) (hw : w ∈ acrossLineWords W i) :
      acrossCapacity W w = max ((n : ℝ) / 16) (acrossOrdinary w).card :=
    capacity_on_exceptional_row w (fun h => hi ((mem_acrossLineWords.mp hw) ▸ h))
  rw [Finset.prod_congr rfl (fun w hw => by rw [hcap w hw])]
  refine exceptional_capacity_product _ _ _ (by exact_mod_cast hn) (Nat.cast_nonneg _)
    (by exact_mod_cast hsparse) (fun _ _ => Nat.cast_nonneg _) ?_ (fun _ _ => Nat.cast_nonneg _) ?_
  · exact_mod_cast ordinary_capacity_sum W i
  · intro w _
    exact_mod_cast (acrossDegree_le_cols w).trans hc

private def swapIntersection (c : IntersectionCells W) : IntersectionCells (transposeGrid W) :=
  ⟨c.val.swap, by
    rcases c with ⟨⟨i, j⟩, hw, hr, hc⟩
    exact ⟨mem_transposeGrid.mpr hw, fun h => hc ((transpose_ordinaryRow W j).mp h),
      fun h => hr ((transpose_ordinaryCol W i).mp h)⟩⟩

private def unswapIntersection (c : IntersectionCells (transposeGrid W)) : IntersectionCells W :=
  ⟨c.val.swap, by
    rcases c with ⟨⟨i, j⟩, hw, hr, hc⟩
    exact ⟨mem_transposeGrid.mp hw, fun h => hc ((transpose_ordinaryCol W j).mpr h),
      fun h => hr ((transpose_ordinaryRow W i).mpr h)⟩⟩

private theorem acrossDegree_transpose (w : DownWords W) :
    intersectionDegree Finset.univ acrossEndpoint (downWordTranspose W w) =
      intersectionDegree Finset.univ downEndpoint w := by
  classical
  unfold intersectionDegree
  apply Finset.card_bij' (fun c _ => unswapIntersection c) (fun c _ => swapIntersection c)
  · intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (downWordTranspose W).injective
      (Finset.mem_filter.mp hc).2⟩
  · intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg (downWordTranspose W)
      (Finset.mem_filter.mp hc).2⟩
  · intro c _
    exact Subtype.ext rfl
  · intro c _
    exact Subtype.ext rfl

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
