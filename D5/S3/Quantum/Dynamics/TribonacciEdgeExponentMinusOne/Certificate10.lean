/- GID: D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Certificate10
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Certificate10
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/MixedWordTrace.mixed_word_trace_ne_exponent_minus_one; instance=D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Certificate10.certificate_10_0
   digest: A closed kernel certificate for all allowed mixed words with 10 runs. -/

import D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.Checker

namespace TribonacciEdgeCertificate
open TribonacciEdgeReplay
set_option maxRecDepth 12000
set_option maxHeartbeats 0
private theorem certificate_10_5 : scan 123 [1,1,1,1,1,-1,-1,-1,-1,-1] = true := by cbv
private theorem certificate_10_6 : scan 123 [1,1,1,1,-2,-1,-1,-1,-1,-1] = true := by cbv
private theorem certificate_10_4 : scan 124 [1,1,1,1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 123 [1,1,1,1,-1,-1,-1,-1,-1,-1] [1,1,1,1,1,-1,-1,-1,-1,-1] [1,1,1,1,-2,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_10_5 certificate_10_6
private theorem certificate_10_8 : scan 123 [1,1,1,-2,1,-1,-1,-1,-1,-1] = true := by cbv
private theorem certificate_10_9 : scan 123 [1,1,1,-2,-2,-1,-1,-1,-1,-1] = true := by cbv
private theorem certificate_10_7 : scan 124 [1,1,1,-2,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 123 [1,1,1,-2,-1,-1,-1,-1,-1,-1] [1,1,1,-2,1,-1,-1,-1,-1,-1] [1,1,1,-2,-2,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_10_8 certificate_10_9
private theorem certificate_10_3 : scan 125 [1,1,1,-1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 124 [1,1,1,-1,-1,-1,-1,-1,-1,-1] [1,1,1,1,-1,-1,-1,-1,-1,-1] [1,1,1,-2,-1,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_10_4 certificate_10_7
private theorem certificate_10_12 : scan 123 [1,1,-2,1,1,-1,-1,-1,-1,-1] = true := by cbv
private theorem certificate_10_13 : scan 123 [1,1,-2,1,-2,-1,-1,-1,-1,-1] = true := by cbv
private theorem certificate_10_11 : scan 124 [1,1,-2,1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 123 [1,1,-2,1,-1,-1,-1,-1,-1,-1] [1,1,-2,1,1,-1,-1,-1,-1,-1] [1,1,-2,1,-2,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_10_12 certificate_10_13
private theorem certificate_10_14 : scan 124 [1,1,-2,-2,-1,-1,-1,-1,-1,-1] = true := by cbv
private theorem certificate_10_10 : scan 125 [1,1,-2,-1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 124 [1,1,-2,-1,-1,-1,-1,-1,-1,-1] [1,1,-2,1,-1,-1,-1,-1,-1,-1] [1,1,-2,-2,-1,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_10_11 certificate_10_14
private theorem certificate_10_2 : scan 126 [1,1,-1,-1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 125 [1,1,-1,-1,-1,-1,-1,-1,-1,-1] [1,1,1,-1,-1,-1,-1,-1,-1,-1] [1,1,-2,-1,-1,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_10_3 certificate_10_10
private theorem certificate_10_18 : scan 123 [1,-2,1,1,1,-1,-1,-1,-1,-1] = true := by cbv
private theorem certificate_10_19 : scan 123 [1,-2,1,1,-2,-1,-1,-1,-1,-1] = true := by cbv
private theorem certificate_10_17 : scan 124 [1,-2,1,1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 123 [1,-2,1,1,-1,-1,-1,-1,-1,-1] [1,-2,1,1,1,-1,-1,-1,-1,-1] [1,-2,1,1,-2,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_10_18 certificate_10_19
private theorem certificate_10_20 : scan 124 [1,-2,1,-2,-1,-1,-1,-1,-1,-1] = true := by cbv
private theorem certificate_10_16 : scan 125 [1,-2,1,-1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 124 [1,-2,1,-1,-1,-1,-1,-1,-1,-1] [1,-2,1,1,-1,-1,-1,-1,-1,-1] [1,-2,1,-2,-1,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_10_17 certificate_10_20
private theorem certificate_10_21 : scan 125 [1,-2,-2,-1,-1,-1,-1,-1,-1,-1] = true := by cbv
private theorem certificate_10_15 : scan 126 [1,-2,-1,-1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 125 [1,-2,-1,-1,-1,-1,-1,-1,-1,-1] [1,-2,1,-1,-1,-1,-1,-1,-1,-1] [1,-2,-2,-1,-1,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_10_16 certificate_10_21
private theorem certificate_10_1 : scan 127 [1,-1,-1,-1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 126 [1,-1,-1,-1,-1,-1,-1,-1,-1,-1] [1,1,-1,-1,-1,-1,-1,-1,-1,-1] [1,-2,-1,-1,-1,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_10_2 certificate_10_15
private theorem certificate_10_26 : scan 123 [-2,1,1,1,1,-1,-1,-1,-1,-1] = true := by cbv
private theorem certificate_10_27 : scan 123 [-2,1,1,1,-2,-1,-1,-1,-1,-1] = true := by cbv
private theorem certificate_10_25 : scan 124 [-2,1,1,1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 123 [-2,1,1,1,-1,-1,-1,-1,-1,-1] [-2,1,1,1,1,-1,-1,-1,-1,-1] [-2,1,1,1,-2,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_10_26 certificate_10_27
private theorem certificate_10_28 : scan 124 [-2,1,1,-2,-1,-1,-1,-1,-1,-1] = true := by cbv
private theorem certificate_10_24 : scan 125 [-2,1,1,-1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 124 [-2,1,1,-1,-1,-1,-1,-1,-1,-1] [-2,1,1,1,-1,-1,-1,-1,-1,-1] [-2,1,1,-2,-1,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_10_25 certificate_10_28
private theorem certificate_10_29 : scan 125 [-2,1,-2,-1,-1,-1,-1,-1,-1,-1] = true := by cbv
private theorem certificate_10_23 : scan 126 [-2,1,-1,-1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 125 [-2,1,-1,-1,-1,-1,-1,-1,-1,-1] [-2,1,1,-1,-1,-1,-1,-1,-1,-1] [-2,1,-2,-1,-1,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_10_24 certificate_10_29
private theorem certificate_10_30 : scan 126 [-2,-2,-1,-1,-1,-1,-1,-1,-1,-1] = true := by cbv
private theorem certificate_10_22 : scan 127 [-2,-1,-1,-1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 126 [-2,-1,-1,-1,-1,-1,-1,-1,-1,-1] [-2,1,-1,-1,-1,-1,-1,-1,-1,-1] [-2,-2,-1,-1,-1,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_10_23 certificate_10_30
theorem certificate_10_0 : scan 128 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 127 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1] [1,-1,-1,-1,-1,-1,-1,-1,-1,-1] [-2,-1,-1,-1,-1,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_10_1 certificate_10_22
end TribonacciEdgeCertificate
