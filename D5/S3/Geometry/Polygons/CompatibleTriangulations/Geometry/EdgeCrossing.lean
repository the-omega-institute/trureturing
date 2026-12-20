/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/EdgeCrossing
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Edge crossing for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.HullOrderType
import D5.S3.Geometry.Polygons.WeightedReflexivity.SimpleCycles

namespace CompatibleTriangulations

open Set

theorem openSegment_crossing_iff_opposite_sides (a b c d : CTPoint)
    (h₁ : ctDet a b c ≠ 0) (h₂ : ctDet c d a ≠ 0) :
    (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty ↔
      ctDet a b c * ctDet a b d < 0 ∧ ctDet c d a * ctDet c d b < 0 :=
  ReflexivityWalk.intersection_iff_opposite_turns a b c d h₁ h₂

theorem openSegment_crossing_of_sameOrderType {I : Type}
    {p q : I → CTPoint} (hp : ctGeneral p) (hq : ctGeneral q)
    (hs : ctSameOrderType p q)
    {a b c d : I} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hcd : c ≠ d) :
    (openSegment ℝ (p a) (p b) ∩ openSegment ℝ (p c) (p d)).Nonempty ↔
      (openSegment ℝ (q a) (q b) ∩ openSegment ℝ (q c) (q d)).Nonempty := by
  rw [openSegment_crossing_iff_opposite_sides _ _ _ _
         (hp.2 a b c hab hbc hac.symm) (hp.2 c d a hcd had.symm hac),
      openSegment_crossing_iff_opposite_sides _ _ _ _
         (hq.2 a b c hab hbc hac.symm) (hq.2 c d a hcd had.symm hac)]
  have same_product (i j k l : I) :
      ctDet (p i) (p j) (p k) * ctDet (p i) (p j) (p l) < 0 ↔
        ctDet (q i) (q j) (q k) * ctDet (q i) (q j) (q l) < 0 := by
    simpa only [mul_neg_iff] using or_congr
      (and_congr (hs i j k).1 (hs i j l).2)
      (and_congr (hs i j k).2 (hs i j l).1)
  exact and_congr (same_product a b c d) (same_product c d a b)

end CompatibleTriangulations
