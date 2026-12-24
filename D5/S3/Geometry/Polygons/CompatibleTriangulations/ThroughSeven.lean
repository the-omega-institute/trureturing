/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughSeven
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Transport the compatibility proof back to arbitrary point labellings. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.PivotSmall
import D5.S3.Geometry.Polygons.CompatibleTriangulations.SevenCompatible

namespace CompatibleTriangulations

theorem compatible_through_seven (n : Nat) (p q : Fin n → CTPoint)
    (lo : 3 ≤ n) (hi : n ≤ 7) (hp : ctGeneral p) (hq : ctGeneral q)
    (hh : (ctBoundary p).ncard = (ctBoundary q).ncard) :
    ∃ e : Fin n ≃ Fin n, ctCompatible p (q ∘ e) := by
  by_cases hSeven : n = 7
  · subst n
    exact compatible_seven p q hp hq hh
  · apply compatible_of_sorted lo _ hp hq hh
    intro a b ha hb hax hbx he
    exact compatible_sorted_through_six n a b lo (by omega) ha hb hax hbx he

end CompatibleTriangulations
