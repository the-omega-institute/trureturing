/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/Certificates
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/Certificates.cases_checked
   digest: Combine exact sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.MarkedCertificate

open LineAllEven42059.Sweep LineAllEven42059.Sweep.RealSweep

namespace MarkedDeterminantCertificates0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false


def cases : List (Schedule × Certificate) := []

theorem cases_checked : cases.all (fun p => checkCertificate 0 p.1 p.2) = true :=
  rfl

theorem cases_count : cases.length = 0 := by decide +kernel

end MarkedDeterminantCertificates0
