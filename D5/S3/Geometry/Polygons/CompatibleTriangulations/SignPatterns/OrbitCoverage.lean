/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/OrbitCoverage
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Orbit coverage for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.FamilyPairProof
import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.ReductionSort

namespace CompatibleTriangulations

open FiniteMeshChecks

namespace PackedSignSearch

def rowIndex (rows : List FamilyRow) : Array (Nat × Nat) :=
  (sortForKernel (fun x y : Nat × Nat => x.1 ≤ y.1)
    (rows.zipIdx.map (fun (r,i) => (r.signs,i)))).toArray

end PackedSignSearch

end CompatibleTriangulations
