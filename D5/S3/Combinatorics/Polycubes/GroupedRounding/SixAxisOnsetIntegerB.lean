/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisOnsetIntegerB
   generality: I
   mirror-B: none(waiver:covered-by-six-axis-sharp-onset-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisSharpOnset.physical_step120_from_iff; instance=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisOnsetIntegerB.capIndicesB
   digest: Tight signed rows force the required integer upper bounds. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnsetResidueData

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisResidueCertificate
open SixAxisStationaryGap SixAxisStationaryRowEncoding FourAxisOddRadiusOnset

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private theorem integer_cap_614_4 : (checkedCertificates[143]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 58
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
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

private theorem integer_cap_615_3 : (checkedCertificates[146]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_622_3 : (checkedCertificates[157]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 3 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 58
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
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

private theorem integer_cap_623_5 : (checkedCertificates[162]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 5 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_623_7 : (checkedCertificates[164]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 7 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 5
  omega

private theorem integer_cap_625_4 : (checkedCertificates[166]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have lower4 := fit.1 4 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_628_4 : (checkedCertificates[168]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 58
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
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

private theorem integer_cap_629_4 : (checkedCertificates[170]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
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

private theorem integer_cap_631_4 : (checkedCertificates[172]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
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

private theorem integer_cap_641_3 : (checkedCertificates[179]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 58
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 49
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_642_3 : (checkedCertificates[182]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 49
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_643_3 : (checkedCertificates[185]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 49
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_645_3 : (checkedCertificates[188]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 58
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_646_3 : (checkedCertificates[191]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_647_4 : (checkedCertificates[195]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have lower4 := fit.1 4 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_648_3 : (checkedCertificates[196]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 49
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_649_4 : (checkedCertificates[200]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have lower4 := fit.1 4 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_651_3 : (checkedCertificates[201]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 58
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_652_3 : (checkedCertificates[204]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_653_4 : (checkedCertificates[208]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have lower4 := fit.1 4 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_654_4 : (checkedCertificates[210]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have lower4 := fit.1 4 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_656_4 : (checkedCertificates[212]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 58
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_657_4 : (checkedCertificates[214]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_658_4 : (checkedCertificates[216]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_659_5 : (checkedCertificates[219]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 5 := fit.2.1 0 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 5
  omega

private theorem integer_cap_660_4 : (checkedCertificates[221]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 5 - x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 62
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 49
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 41
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_666_3 : (checkedCertificates[228]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 5 - x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 62
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 25
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_669_3 : (checkedCertificates[231]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 3 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 58
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 3
  omega

private theorem integer_cap_670_4 : (checkedCertificates[235]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_677_4 : (checkedCertificates[243]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 58
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

def capIndicesB : List ℕ := [143, 146, 157, 162, 164, 166, 168, 170, 172, 179, 182, 185, 188, 191, 195, 196, 200, 201, 204, 208, 210, 212, 214, 216, 219, 221, 228, 231, 235, 243]
theorem checkedCapsB (i : ℕ) (member : i ∈ capIndicesB) (bound : i < checkedCertificates.length) :
    (checkedCertificates[i]'bound).IntegerCap := by
  simp only [capIndicesB, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact integer_cap_614_4
  · exact integer_cap_615_3
  · exact integer_cap_622_3
  · exact integer_cap_623_5
  · exact integer_cap_623_7
  · exact integer_cap_625_4
  · exact integer_cap_628_4
  · exact integer_cap_629_4
  · exact integer_cap_631_4
  · exact integer_cap_641_3
  · exact integer_cap_642_3
  · exact integer_cap_643_3
  · exact integer_cap_645_3
  · exact integer_cap_646_3
  · exact integer_cap_647_4
  · exact integer_cap_648_3
  · exact integer_cap_649_4
  · exact integer_cap_651_3
  · exact integer_cap_652_3
  · exact integer_cap_653_4
  · exact integer_cap_654_4
  · exact integer_cap_656_4
  · exact integer_cap_657_4
  · exact integer_cap_658_4
  · exact integer_cap_659_5
  · exact integer_cap_660_4
  · exact integer_cap_666_3
  · exact integer_cap_669_3
  · exact integer_cap_670_4
  · exact integer_cap_677_4
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisResidueCertificate
