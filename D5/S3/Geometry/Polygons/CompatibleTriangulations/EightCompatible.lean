/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/EightCompatible
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/EightCompatible.compatible_eight
   digest: Use checked representatives to triangulate eight-point sets. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.GeometryFromTree
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Orbits.EightOrbitCoverage
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPairCoverage
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.UnsortedCompatibility

namespace CompatibleTriangulations

open PackedSignSearch

set_option maxRecDepth 4096 in
private theorem orbitRows_match : allRows8.map FamilyRow.signs = orbitTree8.signatures := by
  decide +kernel

theorem compatible_eight (p q : Fin 8 → CTPoint)
    (hp : ctGeneral p) (hq : ctGeneral q)
    (hh : (ctBoundary p).ncard = (ctBoundary q).ncard) :
    ∃ e : Fin 8 ≃ Fin 8, ctCompatible p (q ∘ e) := by
  apply compatible_of_sorted (by decide : 3 ≤ 8) _ hp hq hh
  intro a b hA hB hax hbx he
  exact compatible_sorted_eight_of_tree_orbits orbitTree8 allRows8 orbitRows_match allRows8_check
    eight_pairs eight_orbits hA hB hax hbx he

end CompatibleTriangulations
