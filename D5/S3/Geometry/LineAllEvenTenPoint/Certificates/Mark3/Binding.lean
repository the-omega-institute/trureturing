import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Paths
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark3.Certificates

open LineAllEven42059.Sweep LineAllEven42059.Sweep.RealSweep

namespace MarkedDeterminantCertificates3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem paths_are_certificate_keys :
    MarkedDeterminantCoverage3.paths = cases.map Prod.fst := by rfl

theorem path_count : (markedEightSchedulesWithoutFourAt 3).length = 1460 := by
  simpa only [MarkedDeterminantCoverage3.paths_eq, paths_are_certificate_keys, List.length_map]
    using cases_count

theorem member_checked {s : Schedule} (h : s ∈ markedEightSchedulesWithoutFourAt 3) :
    ∃ c, checkCertificate 3 s c = true := by
  rw [MarkedDeterminantCoverage3.paths_eq, paths_are_certificate_keys] at h
  obtain ⟨⟨s', c⟩, hcase, rfl⟩ := List.mem_map.mp h
  exact ⟨c, List.all_eq_true.mp cases_checked _ hcase⟩

end MarkedDeterminantCertificates3
