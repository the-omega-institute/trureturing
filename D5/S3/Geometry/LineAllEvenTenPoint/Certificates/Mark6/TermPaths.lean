/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/TermPaths
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/TermPaths.paths_eq
   digest: Combine exact sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.TermPaths.Part04

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def paths : List Schedule := out755

theorem paths_eq : markedEightSchedulesWithoutFourAt 6 = paths := by
  exact (searchWithoutFour_eq 6).symm.trans ((fastSearch_eq 6 14 (List.range 8)).symm.trans checked755)

end MarkedDeterminantCoverage6
