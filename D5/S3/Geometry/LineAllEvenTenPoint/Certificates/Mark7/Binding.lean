import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark7.TermPaths
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark7.Certificates

open LineAllEven42059.Sweep LineAllEven42059.Sweep.RealSweep

namespace MarkedDeterminantCertificates7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem paths_are_certificate_keys :
    MarkedDeterminantCoverage7.paths = cases.map Prod.fst := by decide +kernel

theorem path_count : (markedEightSchedulesWithoutFourAt 7).length = 0 := by
  simpa only [MarkedDeterminantCoverage7.paths_eq, paths_are_certificate_keys, List.length_map]
    using cases_count

theorem member_checked {s : Schedule} (h : s ∈ markedEightSchedulesWithoutFourAt 7) :
    ∃ c, checkCertificate 7 s c = true := by
  rw [MarkedDeterminantCoverage7.paths_eq, paths_are_certificate_keys] at h
  obtain ⟨⟨s', c⟩, hcase, rfl⟩ := List.mem_map.mp h
  exact ⟨c, List.all_eq_true.mp cases_checked _ hcase⟩

end MarkedDeterminantCertificates7
