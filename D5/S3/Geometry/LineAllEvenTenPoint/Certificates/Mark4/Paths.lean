/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/Paths
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/Paths.paths_eq
   digest: Combine exact sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.Paths.Part05

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def paths : List Schedule := out1142

theorem paths_eq : markedEightSchedulesWithoutFourAt 4 = paths := by
  exact (searchWithoutFour_eq 4).symm.trans ((fastSearch_eq 4 14 (List.range 8)).symm.trans checked1142)

end MarkedDeterminantCoverage4
