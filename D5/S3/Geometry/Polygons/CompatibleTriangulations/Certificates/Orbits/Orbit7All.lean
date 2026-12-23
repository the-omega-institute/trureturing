/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Orbits/Orbit7All
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Orbits/Orbit7All.allOrbitEntries7_accepted
   digest: Orbit7 all for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Orbits.Orbit7Block000
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Orbits.Orbit7Block001
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Orbits.Orbit7Block002
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Orbits.Orbit7Block003
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Orbits.Orbit7Block004
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Orbits.Orbit7Block005

namespace CompatibleTriangulations

open PackedSignSearch

def allOrbitEntries7 : List (Nat × List OrbitWitness) := [
  Orbit7Block000.entries,
  Orbit7Block001.entries,
  Orbit7Block002.entries,
  Orbit7Block003.entries,
  Orbit7Block004.entries,
  Orbit7Block005.entries
].flatten

theorem allOrbitEntries7_accepted :
    allOrbitEntries7.all (fun (headMask,ws) =>
      checkSignList 6 orbitSignatures7.toArray (pivotTail 7 20 headMask) ws) = true := by
  unfold allOrbitEntries7
  simp only [List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    Orbit7Block000.accepted, Orbit7Block001.accepted, Orbit7Block002.accepted, Orbit7Block003.accepted, Orbit7Block004.accepted, Orbit7Block005.accepted,Bool.and_self]

theorem orbitPrefixes7_covered :
    ∀ mask ∈ pivotHeads 7 20, ∃ ws, (mask,ws) ∈ allOrbitEntries7 := by
  have coverage : (pivotHeads 7 20).all
      (fun mask => (allOrbitEntries7.map Prod.fst).contains mask) = true := by
    decide +kernel
  intro mask hm
  have hit := (List.contains_iff_mem.mp (List.all_eq_true.mp coverage mask hm))
  obtain ⟨⟨headMask,ws⟩,hp,eq⟩ := List.mem_map.mp hit
  exact ⟨ws,eq ▸ hp⟩

end CompatibleTriangulations
