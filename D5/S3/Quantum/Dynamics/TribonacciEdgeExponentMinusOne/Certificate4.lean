/- GID: D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Certificate4
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Certificate4
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/MixedWordTrace.mixed_word_trace_ne_exponent_minus_one; instance=D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Certificate4.certificate_4_0
   digest: A closed kernel certificate for all allowed mixed words with 4 runs. -/

import D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.Checker

namespace TribonacciEdgeCertificate
open TribonacciEdgeReplay
set_option maxRecDepth 12000
set_option maxHeartbeats 0
private theorem certificate_4_1 : scan 127 [1,-1,-1,-1] = true := by cbv
private theorem certificate_4_3 : scan 126 [-2,1,-1,-1] = true := by cbv
private theorem certificate_4_5 : scan 125 [-2,-2,1,-1] = true := by cbv
private theorem certificate_4_7 : scan 124 [-2,-2,-2,1] = true := by cbv
private theorem certificate_4_9 : scan 123 [2,-2,-2,-2] = true := by cbv
private theorem certificate_4_10 : scan 123 [-3,-2,-2,-2] = true := by cbv
private theorem certificate_4_8 : scan 124 [-2,-2,-2,-2] = true := by
  exact join_scan 123 [-2,-2,-2,-2] [2,-2,-2,-2] [-3,-2,-2,-2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_4_9 certificate_4_10
private theorem certificate_4_6 : scan 125 [-2,-2,-2,-1] = true := by
  exact join_scan 124 [-2,-2,-2,-1] [-2,-2,-2,1] [-2,-2,-2,-2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_4_7 certificate_4_8
private theorem certificate_4_4 : scan 126 [-2,-2,-1,-1] = true := by
  exact join_scan 125 [-2,-2,-1,-1] [-2,-2,1,-1] [-2,-2,-2,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_4_5 certificate_4_6
private theorem certificate_4_2 : scan 127 [-2,-1,-1,-1] = true := by
  exact join_scan 126 [-2,-1,-1,-1] [-2,1,-1,-1] [-2,-2,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_4_3 certificate_4_4
theorem certificate_4_0 : scan 128 [-1,-1,-1,-1] = true := by
  exact join_scan 127 [-1,-1,-1,-1] [1,-1,-1,-1] [-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_4_1 certificate_4_2
end TribonacciEdgeCertificate
