/- GID: D5/S3/Geometry/AngularReadouts/FirstGateCoordinates
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FirstGateCoordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: No six-gate candidate starts with gate nine. -/
import D5.S3.Geometry.AngularReadouts.EarlyGateCoordinates

namespace D5.S3.Geometry.AngularReadouts.FirstGateCoordinates
open EarlyGateCoordinates IntervalSlotReader ShiftedPrefixWitness
set_option autoImplicit false

certify_coordinate_slices firstRows using firstSlice below 138

theorem excluded (tail : List Gate) (len : tail.length=5) : ¬candidate (9::tail) :=
  first_of_slices (fun x => visit firstSlice 138 x.val x.isLt firstRows) tail len

end D5.S3.Geometry.AngularReadouts.FirstGateCoordinates
