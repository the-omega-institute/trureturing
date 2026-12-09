/- GID: D5/S3/Geometry/LineAllEvenTenPoint/SixPointSweepCounts
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Six Point Sweep Counts). -/
import D5.S3.Geometry.LineAllEvenTenPoint.WeightedSixPointSweep

/-! Kernel reduction of the two weighted enumeration counts. -/

namespace LineAllEven42059.Sweep

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem weightedSixSchedules_count : weightedSixSchedules.length = 48 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem paritySixSchedules_count : paritySixSchedules.length = 12 := by
  decide +kernel

end LineAllEven42059.Sweep

#print axioms LineAllEven42059.Sweep.weightedSixSchedules_count
#print axioms LineAllEven42059.Sweep.paritySixSchedules_count
