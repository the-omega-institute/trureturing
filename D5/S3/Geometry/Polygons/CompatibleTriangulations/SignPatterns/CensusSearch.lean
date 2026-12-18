/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/CensusSearch
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Census search for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.SignTable

namespace CompatibleTriangulations

abbrev SignKey (n : ℕ) := Fin n × Fin n × Fin n

/-- Keys are ordered with the largest index first, so an added point extends
one complete table for the smaller ground set. -/
def signKeys (n : ℕ) : List (SignKey n) :=
  (List.ofFn (fun (c : Fin n) => c)).flatMap fun c =>
    (List.ofFn (fun (a : Fin n) => a)).flatMap fun a =>
      ((List.ofFn (fun (b : Fin n) => b)).filter (fun b => a < b && b < c)).map
        fun b => (a,b,c)

end CompatibleTriangulations
