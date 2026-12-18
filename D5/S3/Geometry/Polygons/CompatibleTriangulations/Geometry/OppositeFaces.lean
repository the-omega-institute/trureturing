/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/OppositeFaces
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Opposite faces for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.HullSupportFace
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.TriangleHalfplanes

namespace CompatibleTriangulations

open Set

theorem ctArea_inter_of_opposite_halfplanes {I : Type}
    (p : I → CTPoint) (S T : Set I) (a b : CTPoint)
    (hS : ∀ i ∈ S, 0 ≤ ctDet a b (p i))
    (hT : ∀ i ∈ T, 0 ≤ ctDet b a (p i))
    (hzero : S ∩ {i | ctDet a b (p i) = 0} =
      T ∩ {i | ctDet a b (p i) = 0}) :
    ctArea p S ∩ ctArea p T = ctArea p (S ∩ T) := by
  have hneg (x : CTPoint) : ctDet b a x = -ctDet a b x := by
    unfold ctDet
    ring
  have sideS : ∀ x ∈ p '' S, 0 ≤ ctDet a b x := by
    rintro _ ⟨i,hi,rfl⟩
    exact hS i hi
  apply Subset.antisymm
  · rintro x ⟨hxs,hxt⟩
    have hz : ctDet a b x = 0 := by
      have ha := ctArea_nonnegative_halfplane p S a b hS x hxs
      have hb := ctArea_nonnegative_halfplane p T b a hT x hxt
      rw [hneg] at hb
      linarith
    have hx : x ∈ convexHull ℝ (p '' S ∩ {x | ctDet a b x = 0}) := by
      rw [← convexHull_inter_determinant_line a b (p '' S) sideS]
      exact ⟨hxs,hz⟩
    apply (convexHull_mono (s := p '' S ∩ {x | ctDet a b x = 0}) (t := p '' (S ∩ T)) ?_) hx
    rintro _ ⟨⟨i,hi,rfl⟩, hdet⟩
    have hti : i ∈ T ∩ {i | ctDet a b (p i) = 0} := hzero ▸ ⟨hi,hdet⟩
    exact ⟨i, ⟨hi,hti.1⟩, rfl⟩
  · exact subset_inter (convexHull_mono (image_mono inter_subset_left))
      (convexHull_mono (image_mono inter_subset_right))

end CompatibleTriangulations
