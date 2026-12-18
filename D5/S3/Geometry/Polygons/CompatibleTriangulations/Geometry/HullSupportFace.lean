/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/HullSupportFace
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Hull support face for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.SupportingLine

namespace CompatibleTriangulations

open Set

theorem supporting_edge_is_exact_face {I : Type} {p : I → CTPoint}
    {a b : I}
    (hs : ∀ k, k ≠ a → k ≠ b → 0 < ctDet (p a) (p b) (p k)) :
    convexHull ℝ (range p) ∩ {x | ctDet (p a) (p b) x = 0} =
      segment ℝ (p a) (p b) := by
  have detStart : ctDet (p a) (p b) (p a) = 0 := by simp [ctDet]
  have detEnd : ctDet (p a) (p b) (p b) = 0 := by
    unfold ctDet
    ring
  have points : ∀ (k : I), 0 ≤ ctDet (p a) (p b) (p k) := by
    intro k
    by_cases ha : k = a
    · simpa only [ha,detStart] using (le_refl (0 : ℝ))
    by_cases hb : k = b
    · simpa only [hb,detEnd] using (le_refl (0 : ℝ))
    exact (hs k ha hb).le
  rw [convexHull_inter_determinant_line _ _ _ (by
    rintro _ ⟨k,rfl⟩
    exact points k), ← convexHull_pair]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨k,rfl⟩,hk⟩
    by_cases ha : k = a
    · simp [ha]
    by_cases hb : k = b
    · simp [hb]
    change ctDet (p a) (p b) (p k) = 0 at hk
    exact ((hs k ha hb).ne' hk).elim
  · intro hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨mem_range_self a,detStart⟩
    · exact ⟨mem_range_self b,detEnd⟩

end CompatibleTriangulations
