import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.Paths
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.Certificates

open LineAllEven42059.Sweep LineAllEven42059.Sweep.RealSweep

namespace MarkedDeterminantCertificates4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem paths_are_certificate_keys :
    MarkedDeterminantCoverage4.paths = cases.map Prod.fst := by rfl

theorem path_count : (markedEightSchedulesWithoutFourAt 4).length = 1460 := by
  simpa only [MarkedDeterminantCoverage4.paths_eq, paths_are_certificate_keys, List.length_map]
    using cases_count

theorem member_checked {s : Schedule} (h : s ∈ markedEightSchedulesWithoutFourAt 4) :
    ∃ c, checkCertificate 4 s c = true := by
  rw [MarkedDeterminantCoverage4.paths_eq, paths_are_certificate_keys] at h
  obtain ⟨⟨s', c⟩, hcase, rfl⟩ := List.mem_map.mp h
  exact ⟨c, List.all_eq_true.mp cases_checked _ hcase⟩

end MarkedDeterminantCertificates4
