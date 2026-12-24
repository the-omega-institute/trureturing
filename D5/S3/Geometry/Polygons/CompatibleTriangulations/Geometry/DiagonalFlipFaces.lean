/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/DiagonalFlipFaces
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Diagonal flip faces for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.DiagonalFlip
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.SharedEdge

namespace CompatibleTriangulations

open Set

theorem diagonal_flip_face_intersections (a b c d : CTPoint)
    (h : (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty)
    (h₁ : ctDet a c b ≠ 0) (h₂ : ctDet b d a ≠ 0) :
    (convexHull ℝ ({a,b,c} : Set CTPoint) ∩ convexHull ℝ ({a,c,d} : Set CTPoint) =
      segment ℝ a c) ∧
    (convexHull ℝ ({b,c,d} : Set CTPoint) ∩ convexHull ℝ ({b,d,a} : Set CTPoint) =
      segment ℝ b d) := by
  have signs := (openSegment_crossing_iff_opposite_sides a c b d h₁ h₂).mp h
  have exchange (r s t : CTPoint) :
      convexHull ℝ ({r,s,t} : Set CTPoint) = convexHull ℝ ({r,t,s} : Set CTPoint) := by
    congr 1
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  rw [exchange a b c, exchange b c d]
  exact ⟨triangles_intersect_in_shared_segment a c b d signs.1,
    triangles_intersect_in_shared_segment b d c a (by simpa only [mul_comm] using signs.2)⟩

theorem diagonal_flip_quad {I : Type}
    {p q : I → CTPoint} (hp : ctGeneral p) (hq : ctGeneral q)
    (hs : ctSameOrderType p q)
    {a b c d : I} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d)
    (h : (openSegment ℝ (p a) (p c) ∩ openSegment ℝ (p b) (p d)).Nonempty) :
    (ctArea q {a,b,c} ∪ ctArea q {a,c,d} = ctArea q {b,c,d} ∪ ctArea q {b,d,a}) ∧
    (ctArea q {a,b,c} ∩ ctArea q {a,c,d} = segment ℝ (q a) (q c)) ∧
    (ctArea q {b,c,d} ∩ ctArea q {b,d,a} = segment ℝ (q b) (q d)) := by
  have hqcross := (openSegment_crossing_of_sameOrderType hp hq hs
    hac hab had hbc.symm hbd).mp h
  simp only [ctArea_face_triangle]
  have hclosed : (segment ℝ (q a) (q c) ∩ segment ℝ (q b) (q d)).Nonempty := by
    obtain ⟨x, hxac, hxbd⟩ := hqcross
    exact ⟨x, openSegment_subset_segment ℝ _ _ hxac, openSegment_subset_segment ℝ _ _ hxbd⟩
  exact ⟨diagonal_flip_preserves_coverage _ _ _ _ hclosed,
    diagonal_flip_face_intersections _ _ _ _ hqcross
      (hq.2 a c b hac hbc.symm hab.symm) (hq.2 b d a hbd had.symm hab)⟩

end CompatibleTriangulations
