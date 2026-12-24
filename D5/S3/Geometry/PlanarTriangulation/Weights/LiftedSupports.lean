/- GID: D5/S3/Geometry/PlanarTriangulation/Weights/LiftedSupports
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lift planar points with a prescribed height. -/

import D5.S3.Geometry.PlanarTriangulation.Weights.HeightPerturb

namespace D5.S3.Geometry.PlanarTriangulation

open Finset
open scoped BigOperators

def liftedPoint {ι : Type*} (p : ι → Point) (h : ι → ℝ) (i : ι) :
    Point × ℝ := (p i,h i)

end D5.S3.Geometry.PlanarTriangulation
