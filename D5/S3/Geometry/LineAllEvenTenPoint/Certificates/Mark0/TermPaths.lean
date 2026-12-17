/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/TermPaths
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/TermPaths.paths_eq
   digest: Combine exact sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark0.TermPaths.Part08

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def paths : List Schedule := out1794

theorem paths_eq : markedEightSchedulesWithoutFourAt 0 = paths := by
  exact (searchWithoutFour_eq 0).symm.trans ((fastSearch_eq 0 14 (List.range 8)).symm.trans checked1794)

end MarkedDeterminantCoverage0
