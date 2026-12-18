/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Orbits/Orbit7Block005
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/GeometryFromTree.geometry_of_tree_orbits; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Orbits/Orbit7Block005.accepted
   digest: Replay the normalized sign-table relabellings in group 005. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Orbits.OrbitSignatures7

namespace CompatibleTriangulations

open PackedSignSearch

def Orbit7Block005.entries : List (Nat × List OrbitWitness) := [
  (524287,[(125,3509521),(114,3380244),(99,3380244),(97,367011),(99,3509521),(44,3509521),(22,1889300),(114,3509521),(98,3509521),(20,3509521),(88,3509521),(72,1882132),(5,1882132),(1,1882132)]),
  (1048575,[(109,3509521),(106,3380244),(74,3380244),(72,3448998),(74,3509521),(8,3448998),(9,381347),(1,381347),(106,3509521),(73,3509521),(8,3509521),(5,3474744),(72,3509521),(5,3509521),(1,3509521),(0,684768)])
]

theorem Orbit7Block005.accepted :
    Orbit7Block005.entries.all (fun (headMask,ws) =>
      checkSignList 6 orbitSignatures7.toArray (pivotTail 7 20 headMask) ws) = true := by
  decide +kernel

end CompatibleTriangulations
