/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; instance=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Meshes/Family8All.allRows8_check
   digest: Equal hull sizes permit compatible triangulations through eight points. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.ThroughSeven
import D5.S3.Geometry.Polygons.CompatibleTriangulations.EightCompatible

namespace CompatibleTriangulations

theorem compatible_through_eight (n : ℕ) (p q : Fin n → CTPoint)
    (hn : 3 ≤ n) (hp : ctGeneral p) (hq : ctGeneral q)
    (hh : (ctBoundary p).ncard = (ctBoundary q).ncard) (h8 : n ≤ 8) :
    ∃ e : Fin n ≃ Fin n, ctCompatible p (q ∘ e) := by
  by_cases he : n = 8
  · subst n
    exact compatible_eight p q hp hq hh
  · exact compatible_through_seven n p q hn (by omega) hp hq hh

end CompatibleTriangulations
