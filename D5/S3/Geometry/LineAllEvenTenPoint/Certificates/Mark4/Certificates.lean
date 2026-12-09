/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/Certificates
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/Certificates.cases_checked
   digest: Combine exact sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.Certificates.Mark4.Certificates.Part05

open LineAllEven42059.Sweep LineAllEven42059.Sweep.RealSweep

namespace MarkedDeterminantCertificates4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

def cases : List (Schedule × Certificate) := cases0 ++
  cases1 ++
  cases2 ++
  cases3 ++
  cases4 ++
  cases5 ++
  cases6 ++
  cases7 ++
  cases8 ++
  cases9 ++
  cases10 ++
  cases11 ++
  cases12 ++
  cases13 ++
  cases14 ++
  cases15 ++
  cases16 ++
  cases17 ++
  cases18 ++
  cases19 ++
  cases20 ++
  cases21 ++
  cases22 ++
  cases23 ++
  cases24 ++
  cases25 ++
  cases26 ++
  cases27 ++
  cases28 ++
  cases29 ++
  cases30 ++
  cases31 ++
  cases32 ++
  cases33 ++
  cases34 ++
  cases35 ++
  cases36 ++
  cases37 ++
  cases38 ++
  cases39 ++
  cases40 ++
  cases41 ++
  cases42 ++
  cases43 ++
  cases44 ++
  cases45 ++
  cases46 ++
  cases47 ++
  cases48 ++
  cases49 ++
  cases50 ++
  cases51 ++
  cases52 ++
  cases53 ++
  cases54 ++
  cases55 ++
  cases56 ++
  cases57 ++
  cases58 ++
  cases59 ++
  cases60

theorem cases_checked : cases.all (fun p => checkCertificate 4 p.1 p.2) = true :=
  by simp only [cases, List.all_append, cases0_checked, cases1_checked, cases2_checked, cases3_checked, cases4_checked, cases5_checked, cases6_checked, cases7_checked, cases8_checked, cases9_checked, cases10_checked, cases11_checked, cases12_checked, cases13_checked, cases14_checked, cases15_checked, cases16_checked, cases17_checked, cases18_checked, cases19_checked, cases20_checked, cases21_checked, cases22_checked, cases23_checked, cases24_checked, cases25_checked, cases26_checked, cases27_checked, cases28_checked, cases29_checked, cases30_checked, cases31_checked, cases32_checked, cases33_checked, cases34_checked, cases35_checked, cases36_checked, cases37_checked, cases38_checked, cases39_checked, cases40_checked, cases41_checked, cases42_checked, cases43_checked, cases44_checked, cases45_checked, cases46_checked, cases47_checked, cases48_checked, cases49_checked, cases50_checked, cases51_checked, cases52_checked, cases53_checked, cases54_checked, cases55_checked, cases56_checked, cases57_checked, cases58_checked, cases59_checked, cases60_checked, Bool.and_self, List.all_nil]

theorem cases_count : cases.length = 1460 := by decide +kernel

end MarkedDeterminantCertificates4
