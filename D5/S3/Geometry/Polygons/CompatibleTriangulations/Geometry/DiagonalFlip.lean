/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/DiagonalFlip
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Diagonal flip for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.EdgeCrossing

namespace CompatibleTriangulations

open Set

private theorem segment_split {a b z : CTPoint}
    (hz : z ∈ segment ℝ a b) :
    segment ℝ a b = segment ℝ a z ∪ segment ℝ z b := by
  apply Subset.antisymm
  · intro x hx
    by_cases hax : x = a
    · exact Or.inl (hax.symm ▸ left_mem_segment ℝ a z)
    by_cases hbx : x = b
    · exact Or.inr (hbx.symm ▸ right_mem_segment ℝ z b)
    have h_open := mem_openSegment_of_ne_left_right (Ne.symm hax) (Ne.symm hbx) hx
    have h_range : z ∈ range (AffineMap.lineMap a b : ℝ → CTPoint) := by
      rw [segment_eq_image_lineMap] at hz
      exact image_subset_range _ _ hz
    rcases openSegment_subset_union a b h_range h_open with heq | hx'
    · exact Or.inl ((mem_singleton_iff.mp heq).symm ▸ right_mem_segment ℝ a z)
    · exact hx'.elim (fun h => Or.inl (openSegment_subset_segment ℝ _ _ h))
        (fun h => Or.inr (openSegment_subset_segment ℝ _ _ h))
  · have h := convex_segment (𝕜 := ℝ) a b
    exact union_subset (h.segment_subset (left_mem_segment ℝ a b) hz)
      (h.segment_subset hz (right_mem_segment ℝ a b))

private theorem triangle_subset_quad (a b c d : CTPoint) :
    convexHull ℝ ({a,b,c} : Set CTPoint) ⊆ convexHull ℝ ({a,c,b,d} : Set CTPoint) := by
  apply convexHull_mono
  simp only [insert_subset_iff, mem_insert_iff, singleton_subset_iff, mem_singleton_iff, true_or,
    or_true, and_true]

theorem quadrilateral_cover_of_crossing_diagonals (a b c d : CTPoint)
    (h : (segment ℝ a c ∩ segment ℝ b d).Nonempty) :
    convexHull ℝ ({a,c,b,d} : Set CTPoint) =
      convexHull ℝ ({a,b,c} : Set CTPoint) ∪ convexHull ℝ ({a,c,d} : Set CTPoint) := by
  obtain ⟨z,hzac,hzbd⟩ := h
  apply Subset.antisymm
  · rw [← convexJoin_segments, segment_split hzbd, convexJoin_union_right]
    have hac (x : CTPoint) (hx : x ∈ segment ℝ a c) :
        x ∈ convexHull ℝ ({a,b,c} : Set CTPoint) ∧
          x ∈ convexHull ℝ ({a,c,d} : Set CTPoint) :=
      ⟨segment_subset_convexHull (by simp) (by simp) hx,
       segment_subset_convexHull (by simp) (by simp) hx⟩
    apply union_subset
    · apply subset_union_of_subset_left
      apply convexJoin_subset
      · exact fun x hx => (hac x hx).1
      · exact (convex_convexHull ℝ _).segment_subset (subset_convexHull _ _ (by simp)) (hac z hzac).1
      · exact convex_convexHull ℝ _
    · apply subset_union_of_subset_right
      apply convexJoin_subset
      · exact fun x hx => (hac x hx).2
      · exact (convex_convexHull ℝ _).segment_subset (hac z hzac).2 (subset_convexHull _ _ (by simp))
      · exact convex_convexHull ℝ _
  · refine union_subset (triangle_subset_quad a b c d) (convexHull_mono ?_)
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
    tauto

theorem diagonal_flip_preserves_coverage (a b c d : CTPoint)
    (h : (segment ℝ a c ∩ segment ℝ b d).Nonempty) :
    convexHull ℝ ({a,b,c} : Set CTPoint) ∪ convexHull ℝ ({a,c,d} : Set CTPoint) =
      convexHull ℝ ({b,c,d} : Set CTPoint) ∪ convexHull ℝ ({b,d,a} : Set CTPoint) := by
  have hc : (segment ℝ b d ∩ segment ℝ c a).Nonempty := by
    rw [segment_symm ℝ c a, inter_comm]
    exact h
  rw [← quadrilateral_cover_of_crossing_diagonals a b c d h,
    ← quadrilateral_cover_of_crossing_diagonals b c d a hc]
  congr 1
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

end CompatibleTriangulations
