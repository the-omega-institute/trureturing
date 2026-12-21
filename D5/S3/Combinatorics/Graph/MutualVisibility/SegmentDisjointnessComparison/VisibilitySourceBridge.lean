/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison/VisibilitySourceBridge
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: none
   digest: Identification of the ten segment indices with all real segments. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityGeometry
import Mathlib.Combinatorics.SimpleGraph.Basic
import Batteries.Tactic.OpenPrivate

/-! The vertex indexing and the real closed-segment graphs for the two configurations. -/

set_option autoImplicit false

namespace VisibilitySourceBridge

open VisibilityGeometry

open private endpoints_ordered endpoints_complete endpoints_injective
  pointsA_injective pointsB_injective pointsA_no_three_collinear pointsB_no_three_collinear
  disjoint_A_iff disjoint_B_iff from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityGeometry

/-- All closed segments between distinct members of the given point set. -/
def geometricSegments (p : PointIndex → RPoint) : Set (Set RPoint) :=
  {s | ∃ x ∈ Set.range p, ∃ y ∈ Set.range p, x ≠ y ∧ s = segment ℝ x y}

private theorem range_closedSegment (p : PointIndex → RPoint) (hp : Function.Injective p) :
    Set.range (closedSegment p) = geometricSegments p := by
  ext s
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨_, Set.mem_range_self _, _, Set.mem_range_self _,
      fun h => (endpoints_ordered e).ne (hp h), rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab, rfl⟩
    rcases lt_or_gt_of_ne (fun h : a = b => hab (congrArg p h)) with h | h
    · obtain ⟨e, he⟩ := endpoints_complete a b h
      exact ⟨e, by simp [closedSegment, he]⟩
    · obtain ⟨e, he⟩ := endpoints_complete b a h
      exact ⟨e, by simpa [closedSegment, he] using segment_symm ℝ (p b) (p a)⟩

/-- In general position the only input points on a segment are its endpoints. -/
private theorem mem_closedSegment_iff (p : PointIndex → RPoint)
    (hcol : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ¬ Collinear ℝ ({p i, p j, p k} : Set RPoint))
    (e : Vertex) (k : PointIndex) :
    p k ∈ closedSegment p e ↔ k = (endpoints e).1 ∨ k = (endpoints e).2 := by
  constructor
  · intro hmem
    by_contra! h
    have hline : p k ∈ affineSpan ℝ ({p (endpoints e).1, p (endpoints e).2} : Set RPoint) := by
      rw [closedSegment, segment_eq_image_lineMap] at hmem
      obtain ⟨t, _, ht⟩ := hmem
      exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, ht⟩
    exact hcol k (endpoints e).1 (endpoints e).2 h.1 h.2 (endpoints_ordered e).ne
      (collinear_insert_of_mem_affineSpan_pair hline)
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

private theorem closedSegment_injective (p : PointIndex → RPoint)
    (hcol : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ¬ Collinear ℝ ({p i, p j, p k} : Set RPoint)) :
    Function.Injective (closedSegment p) := by
  intro e f hef
  have hleft := (mem_closedSegment_iff p hcol f (endpoints e).1).mp
    (hef ▸ left_mem_segment ℝ (p (endpoints e).1) (p (endpoints e).2))
  have hright := (mem_closedSegment_iff p hcol f (endpoints e).2).mp
    (hef ▸ right_mem_segment ℝ (p (endpoints e).1) (p (endpoints e).2))
  have he := endpoints_ordered e
  have hf := endpoints_ordered f
  apply endpoints_injective
  rcases hleft with hleft | hleft <;> rcases hright with hright | hright
  · exact (he.ne (hleft.trans hright.symm)).elim
  · exact Prod.ext hleft hright
  · exact (he.not_ge (hright.trans_le (hf.le.trans_eq hleft.symm))).elim
  · exact (he.ne (hleft.trans hright.symm)).elim

private theorem segment_index_A :
    Function.Injective (closedSegment pointsA) ∧
      Set.range (closedSegment pointsA) = geometricSegments pointsA :=
  ⟨closedSegment_injective pointsA pointsA_no_three_collinear,
    range_closedSegment pointsA pointsA_injective⟩

private theorem segment_index_B :
    Function.Injective (closedSegment pointsB) ∧
      Set.range (closedSegment pointsB) = geometricSegments pointsB :=
  ⟨closedSegment_injective pointsB pointsB_no_three_collinear,
    range_closedSegment pointsB pointsB_injective⟩


/-- The graph on the ten segment indices, with real set disjointness as adjacency. -/
def segmentGraph (p : PointIndex → RPoint) : SimpleGraph Vertex where
  Adj i j := Disjoint (closedSegment p i) (closedSegment p j)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => Set.disjoint_left.mp h
    (left_mem_segment ℝ (p (endpoints i).1) (p (endpoints i).2))
    (left_mem_segment ℝ (p (endpoints i).1) (p (endpoints i).2))⟩


/-- The undirected simple graph specified by a list of pairs of segment indices. -/
def expectedGraph (edges : List (Vertex × Vertex)) : SimpleGraph Vertex :=
  SimpleGraph.fromRel fun i j => (i, j) ∈ edges

private theorem segmentGraph_A : segmentGraph pointsA = expectedGraph edgesA := by
  ext i j
  constructor
  · intro h
    exact ⟨h.ne, (disjoint_A_iff i j).mp h⟩
  · intro h
    exact (disjoint_A_iff i j).mpr h.2

private theorem segmentGraph_B : segmentGraph pointsB = expectedGraph edgesB := by
  ext i j
  constructor
  · intro h
    exact ⟨h.ne, (disjoint_B_iff i j).mp h⟩
  · intro h
    exact (disjoint_B_iff i j).mpr h.2

end VisibilitySourceBridge
