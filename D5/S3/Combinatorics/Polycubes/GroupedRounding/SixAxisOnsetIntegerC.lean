/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisOnsetIntegerC
   generality: I
   mirror-B: none(waiver:covered-by-six-axis-sharp-onset-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisSharpOnset.physical_step120_from_iff; instance=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisOnsetIntegerC.capIndicesC
   digest: Tight signed rows force the required integer upper bounds. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnsetResidueData

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisResidueCertificate
open SixAxisStationaryGap SixAxisStationaryRowEncoding FourAxisOddRadiusOnset

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private theorem integer_cap_682_3 : (checkedCertificates[248]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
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

private theorem integer_cap_684_3 : (checkedCertificates[251]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 5 - x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 62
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
  change score ≤ 4
  omega

private theorem integer_cap_684_5 : (checkedCertificates[253]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 5 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 5 - x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 62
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
  change score ≤ 5
  omega

private theorem integer_cap_688_3 : (checkedCertificates[256]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 5 - x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 62
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 4
  omega

private theorem integer_cap_702_4 : (checkedCertificates[272]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 5 - x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 62
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 53
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 2 + x 0 + x 1 - x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 3
    (by decide +kernel) (by decide +kernel)
  change score ≤ 5
  omega

private theorem integer_cap_847_4 : (checkedCertificates[396]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 58
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 53
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 35
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 19
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  change score ≤ 5
  omega

private theorem integer_cap_848_4 : (checkedCertificates[399]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 53
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 35
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 19
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  change score ≤ 5
  omega

private theorem integer_cap_850_4 : (checkedCertificates[402]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 53
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 35
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 19
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 - x 0 + x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 14
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  change score ≤ 5
  omega

private theorem integer_cap_905_4 : (checkedCertificates[462]'(by decide +kernel)).IntegerCap := by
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
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 35
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 19
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 11
    (by decide +kernel) (by decide +kernel)
  change score ≤ 5
  omega

private theorem integer_cap_907_4 : (checkedCertificates[465]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 35
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 19
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 11
    (by decide +kernel) (by decide +kernel)
  change score ≤ 5
  omega

private theorem integer_cap_909_4 : (checkedCertificates[468]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 37
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 35
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 19
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 11
    (by decide +kernel) (by decide +kernel)
  change score ≤ 5
  omega

private theorem integer_cap_913_4 : (checkedCertificates[475]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 35
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 19
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 11
    (by decide +kernel) (by decide +kernel)
  change score ≤ 5
  omega

private theorem integer_cap_915_4 : (checkedCertificates[478]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 35
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 19
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 11
    (by decide +kernel) (by decide +kernel)
  change score ≤ 5
  omega

private theorem integer_cap_917_4 : (checkedCertificates[481]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 35
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 21
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 19
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 11
    (by decide +kernel) (by decide +kernel)
  change score ≤ 5
  omega

private theorem integer_cap_940_4 : (checkedCertificates[494]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 58
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 53
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 35
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 19
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  change score ≤ 5
  omega

private theorem integer_cap_941_4 : (checkedCertificates[497]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 54
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 53
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 35
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 19
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  change score ≤ 5
  omega

private theorem integer_cap_943_5 : (checkedCertificates[501]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 5 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 53
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 35
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 19
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  change score ≤ 6
  omega

private theorem integer_cap_946_5 : (checkedCertificates[505]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 5 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 53
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 35
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 19
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  change score ≤ 6
  omega

private theorem integer_cap_959_7 : (checkedCertificates[511]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 7 := fit.2.1 0 (by decide +kernel)
  have : score ≤ 5 - x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 62
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 - x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 57
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 53
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 35
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 19
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 - x 1 + x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 13
    (by decide +kernel) (by decide +kernel)
  change score ≤ 8
  omega

private theorem integer_cap_991_4 : (checkedCertificates[513]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 4 - x 0 - x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 60
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 35
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 - x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 19
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 11
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 7
    (by decide +kernel) (by decide +kernel)
  change score ≤ 5
  omega

private theorem integer_cap_1041_4 : (checkedCertificates[542]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 4 + x 0 + x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 51
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 46
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 45
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 29
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 11
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 7
    (by decide +kernel) (by decide +kernel)
  change score ≤ 8
  omega

private theorem integer_cap_1045_4 : (checkedCertificates[545]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 4 + x 0 + x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 51
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 45
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 29
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 11
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 7
    (by decide +kernel) (by decide +kernel)
  change score ≤ 8
  omega

private theorem integer_cap_1047_3 : (checkedCertificates[547]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 3 := fit.2.1 1 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 + x 0 + x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 51
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 - x 0 + x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 30
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 29
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 11
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 7
    (by decide +kernel) (by decide +kernel)
  change score ≤ 7
  omega

private theorem integer_cap_1053_4 : (checkedCertificates[550]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 4 + x 0 + x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 51
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 45
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 29
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 11
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 7
    (by decide +kernel) (by decide +kernel)
  change score ≤ 8
  omega

private theorem integer_cap_1054_4 : (checkedCertificates[553]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 4 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 4 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 4 + x 0 + x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 51
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 45
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 29
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 11
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 7
    (by decide +kernel) (by decide +kernel)
  change score ≤ 8
  omega

private theorem integer_cap_1057_3 : (checkedCertificates[555]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 3 := fit.2.1 1 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 5 - x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 62
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 + x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 51
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 29
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 11
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 7
    (by decide +kernel) (by decide +kernel)
  change score ≤ 7
  omega

private theorem integer_cap_1058_3 : (checkedCertificates[557]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 3 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 3 := fit.2.1 1 (by decide +kernel)
  have lower5 := fit.1 5 (by decide +kernel)
  have : score ≤ 4 + x 0 + x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 51
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 - x 1 + x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 29
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 - x 2 + x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 11
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 7
    (by decide +kernel) (by decide +kernel)
  change score ≤ 7
  omega

private theorem integer_cap_1096_5 : (checkedCertificates[589]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 5 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 5 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 5 - x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 62
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 5 + x 0 - x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 61
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 + x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 51
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 + x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 43
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 + x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 27
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 7
    (by decide +kernel) (by decide +kernel)
  change score ≤ 11
  omega

private theorem integer_cap_1097_5 : (checkedCertificates[592]'(by decide +kernel)).IntegerCap := by
  intro _ score x fit
  have upper0 : x 0 ≤ 5 := fit.2.1 0 (by decide +kernel)
  have upper1 : x 1 ≤ 5 := fit.2.1 1 (by decide +kernel)
  have : score ≤ 5 + x 0 - x 1 + x 2 + x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 61
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 + x 1 - x 2 - x 3 + x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 51
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 + x 1 - x 2 + x 3 - x 4 + x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 43
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 4 + x 0 + x 1 - x 2 + x 3 + x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 27
    (by decide +kernel) (by decide +kernel)
  have : score ≤ 3 + x 0 + x 1 + x 2 - x 3 - x 4 - x 5 := stationary_expanded_row _ _ _ _ _ _ _ fit 7
    (by decide +kernel) (by decide +kernel)
  change score ≤ 11
  omega

def capIndicesC : List ℕ := [248, 251, 253, 256, 272, 396, 399, 402, 462, 465, 468, 475, 478, 481, 494, 497, 501, 505, 511, 513, 542, 545, 547, 550, 553, 555, 557, 589, 592]
theorem checkedCapsC (i : ℕ) (member : i ∈ capIndicesC) (bound : i < checkedCertificates.length) :
    (checkedCertificates[i]'bound).IntegerCap := by
  simp only [capIndicesC, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact integer_cap_682_3
  · exact integer_cap_684_3
  · exact integer_cap_684_5
  · exact integer_cap_688_3
  · exact integer_cap_702_4
  · exact integer_cap_847_4
  · exact integer_cap_848_4
  · exact integer_cap_850_4
  · exact integer_cap_905_4
  · exact integer_cap_907_4
  · exact integer_cap_909_4
  · exact integer_cap_913_4
  · exact integer_cap_915_4
  · exact integer_cap_917_4
  · exact integer_cap_940_4
  · exact integer_cap_941_4
  · exact integer_cap_943_5
  · exact integer_cap_946_5
  · exact integer_cap_959_7
  · exact integer_cap_991_4
  · exact integer_cap_1041_4
  · exact integer_cap_1045_4
  · exact integer_cap_1047_3
  · exact integer_cap_1053_4
  · exact integer_cap_1054_4
  · exact integer_cap_1057_3
  · exact integer_cap_1058_3
  · exact integer_cap_1096_5
  · exact integer_cap_1097_5
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisResidueCertificate
