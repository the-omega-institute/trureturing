/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/Binding
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/Binding.paths_are_certificate_keys
   digest: Bind each filtered sweep for mark 6 to a checked determinant certificate. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.TermPaths
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark6.Certificates

open LineAllEven42059.Sweep LineAllEven42059.Sweep.RealSweep

namespace MarkedDeterminantCertificates6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem paths_are_certificate_keys :
    MarkedDeterminantCoverage6.paths = cases.map Prod.fst := by decide +kernel

theorem path_count : (markedEightSchedulesWithoutFourAt 6).length = 0 := by
  simpa only [MarkedDeterminantCoverage6.paths_eq, paths_are_certificate_keys, List.length_map]
    using cases_count

theorem member_checked {s : Schedule} (h : s ∈ markedEightSchedulesWithoutFourAt 6) :
    ∃ c, checkCertificate 6 s c = true := by
  rw [MarkedDeterminantCoverage6.paths_eq, paths_are_certificate_keys] at h
  obtain ⟨⟨s', c⟩, hcase, rfl⟩ := List.mem_map.mp h
  exact ⟨c, List.all_eq_true.mp cases_checked _ hcase⟩

end MarkedDeterminantCertificates6
