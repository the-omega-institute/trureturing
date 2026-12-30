/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisOnsetIntegerA
   generality: I
   mirror-B: none(waiver:covered-by-six-axis-sharp-onset-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisSharpOnset.physical_step120_from_iff; instance=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisOnsetIntegerA.capIndicesA
   digest: Tight signed rows force the required integer upper bounds. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnsetResidueData

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisResidueCertificate
open SixAxisStationaryGap SixAxisStationaryRowEncoding FourAxisOddRadiusOnset

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private theorem integer_cap_410_4 : (checkedCertificates[6]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 5 - x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 62
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 - x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 33
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 - x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 17
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 9
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_412_3 : (checkedCertificates[9]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 5 - x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 62
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 - x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 17
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 9
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_417_5 : (checkedCertificates[14]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 5 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 49
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 9
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_424_3 : (checkedCertificates[24]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 5 - x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 62
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 49
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 9
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_477_4 : (checkedCertificates[30]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 22
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_480_4 : (checkedCertificates[33]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 38
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 22
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_484_3 : (checkedCertificates[36]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 22
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_492_5 : (checkedCertificates[41]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 5 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_492_6 : (checkedCertificates[42]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 6 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_493_3 : (checkedCertificates[44]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have lower4 := fit.1 4 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_496_4 : (checkedCertificates[47]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_497_3 : (checkedCertificates[49]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have lower4 := fit.1 4 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_506_4 : (checkedCertificates[57]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 49
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_507_4 : (checkedCertificates[61]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 49
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_510_4 : (checkedCertificates[65]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_512_3 : (checkedCertificates[70]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 49
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_516_3 : (checkedCertificates[75]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_519_5 : (checkedCertificates[84]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 5 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 5 - x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 62
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 49
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_519_7 : (checkedCertificates[86]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 7 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 5 - x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 62
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 49
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 5
  omega

private theorem integer_cap_521_4 : (checkedCertificates[88]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have lower4 := fit.1 4 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 5 - x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 62
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_523_4 : (checkedCertificates[90]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have lower4 := fit.1 4 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 5 - x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 62
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 - x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 5
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_588_5 : (checkedCertificates[106]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 5 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 58
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 22
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_594_3 : (checkedCertificates[116]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 3 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 58
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 38
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 22
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_595_3 : (checkedCertificates[119]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 3 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 38
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 22
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_598_3 : (checkedCertificates[122]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 3 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 58
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 22
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_599_3 : (checkedCertificates[125]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 3 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 22
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_602_4 : (checkedCertificates[129]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 58
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 22
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_603_4 : (checkedCertificates[131]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 22
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_610_4 : (checkedCertificates[133]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 58
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_611_4 : (checkedCertificates[137]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

def capIndicesA : List ℕ := [6, 9, 14, 24, 30, 33, 36, 41, 42, 44, 47, 49, 57, 61, 65, 70, 75, 84, 86, 88, 90, 106, 116, 119, 122, 125, 129, 131, 133, 137]
theorem checkedCapsA (i : ℕ) (member : i ∈ capIndicesA) (bound : i < checkedCertificates.length) :
    (checkedCertificates[i]'bound).IntegerCap := by
  simp only [capIndicesA, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact integer_cap_410_4
  · exact integer_cap_412_3
  · exact integer_cap_417_5
  · exact integer_cap_424_3
  · exact integer_cap_477_4
  · exact integer_cap_480_4
  · exact integer_cap_484_3
  · exact integer_cap_492_5
  · exact integer_cap_492_6
  · exact integer_cap_493_3
  · exact integer_cap_496_4
  · exact integer_cap_497_3
  · exact integer_cap_506_4
  · exact integer_cap_507_4
  · exact integer_cap_510_4
  · exact integer_cap_512_3
  · exact integer_cap_516_3
  · exact integer_cap_519_5
  · exact integer_cap_519_7
  · exact integer_cap_521_4
  · exact integer_cap_523_4
  · exact integer_cap_588_5
  · exact integer_cap_594_3
  · exact integer_cap_595_3
  · exact integer_cap_598_3
  · exact integer_cap_599_3
  · exact integer_cap_602_4
  · exact integer_cap_603_4
  · exact integer_cap_610_4
  · exact integer_cap_611_4
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisResidueCertificate
