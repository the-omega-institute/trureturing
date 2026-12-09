/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/Paths
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/Paths.paths_eq
   digest: Combine exact sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark5.Paths.Part03

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

attribute [local irreducible] fastSearch

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def paths : List Schedule := out684

theorem paths_eq : markedEightSchedulesWithoutFourAt 5 = paths := by
  exact (searchWithoutFour_eq 5).symm.trans ((fastSearch_eq 5 14 (List.range 8)).symm.trans checked684)

end MarkedDeterminantCoverage5
