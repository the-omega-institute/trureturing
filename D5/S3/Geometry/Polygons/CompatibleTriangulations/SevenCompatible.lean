/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SevenCompatible
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/SevenCompatible.compatible_seven
   digest: Seven compatible for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.GeometryFromWitnesses
import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.OrbitSignData
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Orbits.Orbit7All
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.RowData7
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.UnsortedCompatibility

namespace CompatibleTriangulations

open PackedSignSearch

private theorem signatures7_match : rows7.map FamilyRow.signs = orbitSignatures7 := by
  decide +kernel

private theorem seven_pairs : checkPairs rows7 = true := by
  decide +kernel

private theorem seven_orbits :
    ∀ mask ∈ pivotHeads 7 20, ∃ ws,
      checkOrbitList 6 rows7.toArray (pivotTail 7 20 mask) ws = true := by
  intro mask hm
  obtain ⟨ws,hEntry⟩ := orbitPrefixes7_covered mask hm
  refine ⟨ws,checkSignList_consumed 6 rows7 orbitSignatures7 signatures7_match _ _ ?_⟩
  exact List.all_eq_true.mp allOrbitEntries7_accepted (mask,ws) hEntry

theorem compatible_seven (p q : Fin 7 → CTPoint)
    (hp : ctGeneral p) (hq : ctGeneral q)
    (hh : (ctBoundary p).ncard = (ctBoundary q).ncard) :
    ∃ e : Fin 7 ≃ Fin 7, ctCompatible p (q ∘ e) := by
  apply compatible_of_sorted (by decide : 3 ≤ 7) _ hp hq hh
  intro a b hA hB hax hbx he
  exact compatible_sorted_of_orbit_lists (by decide) (by decide) rows7 rows7_check
    seven_pairs seven_orbits hA hB hax hbx he

end CompatibleTriangulations
