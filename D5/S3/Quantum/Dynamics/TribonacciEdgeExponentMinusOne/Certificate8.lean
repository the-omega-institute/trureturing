/- GID: D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Certificate8
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Certificate8
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/MixedWordTrace.mixed_word_trace_ne_exponent_minus_one; instance=D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Certificate8.certificate_8_0
   digest: A closed kernel certificate for all allowed mixed words with 8 runs. -/

import D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.Checker

namespace TribonacciEdgeCertificate
open TribonacciEdgeReplay
set_option maxRecDepth 12000
set_option maxHeartbeats 0
private theorem certificate_8_5 : scan 123 [1,1,1,1,1,-1,-1,-1] = true := by cbv
private theorem certificate_8_6 : scan 123 [1,1,1,1,-2,-1,-1,-1] = true := by cbv
private theorem certificate_8_4 : scan 124 [1,1,1,1,-1,-1,-1,-1] = true := by
  exact join_scan 123 [1,1,1,1,-1,-1,-1,-1] [1,1,1,1,1,-1,-1,-1] [1,1,1,1,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_5 certificate_8_6
private theorem certificate_8_8 : scan 123 [1,1,1,-2,1,-1,-1,-1] = true := by cbv
private theorem certificate_8_9 : scan 123 [1,1,1,-2,-2,-1,-1,-1] = true := by cbv
private theorem certificate_8_7 : scan 124 [1,1,1,-2,-1,-1,-1,-1] = true := by
  exact join_scan 123 [1,1,1,-2,-1,-1,-1,-1] [1,1,1,-2,1,-1,-1,-1] [1,1,1,-2,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_8 certificate_8_9
private theorem certificate_8_3 : scan 125 [1,1,1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 124 [1,1,1,-1,-1,-1,-1,-1] [1,1,1,1,-1,-1,-1,-1] [1,1,1,-2,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_4 certificate_8_7
private theorem certificate_8_12 : scan 123 [1,1,-2,1,1,-1,-1,-1] = true := by cbv
private theorem certificate_8_13 : scan 123 [1,1,-2,1,-2,-1,-1,-1] = true := by cbv
private theorem certificate_8_11 : scan 124 [1,1,-2,1,-1,-1,-1,-1] = true := by
  exact join_scan 123 [1,1,-2,1,-1,-1,-1,-1] [1,1,-2,1,1,-1,-1,-1] [1,1,-2,1,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_12 certificate_8_13
private theorem certificate_8_15 : scan 123 [1,1,-2,-2,1,-1,-1,-1] = true := by cbv
private theorem certificate_8_16 : scan 123 [1,1,-2,-2,-2,-1,-1,-1] = true := by cbv
private theorem certificate_8_14 : scan 124 [1,1,-2,-2,-1,-1,-1,-1] = true := by
  exact join_scan 123 [1,1,-2,-2,-1,-1,-1,-1] [1,1,-2,-2,1,-1,-1,-1] [1,1,-2,-2,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_15 certificate_8_16
private theorem certificate_8_10 : scan 125 [1,1,-2,-1,-1,-1,-1,-1] = true := by
  exact join_scan 124 [1,1,-2,-1,-1,-1,-1,-1] [1,1,-2,1,-1,-1,-1,-1] [1,1,-2,-2,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_11 certificate_8_14
private theorem certificate_8_2 : scan 126 [1,1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 125 [1,1,-1,-1,-1,-1,-1,-1] [1,1,1,-1,-1,-1,-1,-1] [1,1,-2,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_3 certificate_8_10
private theorem certificate_8_20 : scan 123 [1,-2,1,1,1,-1,-1,-1] = true := by cbv
private theorem certificate_8_21 : scan 123 [1,-2,1,1,-2,-1,-1,-1] = true := by cbv
private theorem certificate_8_19 : scan 124 [1,-2,1,1,-1,-1,-1,-1] = true := by
  exact join_scan 123 [1,-2,1,1,-1,-1,-1,-1] [1,-2,1,1,1,-1,-1,-1] [1,-2,1,1,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_20 certificate_8_21
private theorem certificate_8_23 : scan 123 [1,-2,1,-2,1,-1,-1,-1] = true := by cbv
private theorem certificate_8_24 : scan 123 [1,-2,1,-2,-2,-1,-1,-1] = true := by cbv
private theorem certificate_8_22 : scan 124 [1,-2,1,-2,-1,-1,-1,-1] = true := by
  exact join_scan 123 [1,-2,1,-2,-1,-1,-1,-1] [1,-2,1,-2,1,-1,-1,-1] [1,-2,1,-2,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_23 certificate_8_24
private theorem certificate_8_18 : scan 125 [1,-2,1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 124 [1,-2,1,-1,-1,-1,-1,-1] [1,-2,1,1,-1,-1,-1,-1] [1,-2,1,-2,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_19 certificate_8_22
private theorem certificate_8_27 : scan 123 [1,-2,-2,1,1,-1,-1,-1] = true := by cbv
private theorem certificate_8_28 : scan 123 [1,-2,-2,1,-2,-1,-1,-1] = true := by cbv
private theorem certificate_8_26 : scan 124 [1,-2,-2,1,-1,-1,-1,-1] = true := by
  exact join_scan 123 [1,-2,-2,1,-1,-1,-1,-1] [1,-2,-2,1,1,-1,-1,-1] [1,-2,-2,1,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_27 certificate_8_28
private theorem certificate_8_30 : scan 123 [1,-2,-2,-2,1,-1,-1,-1] = true := by cbv
private theorem certificate_8_31 : scan 123 [1,-2,-2,-2,-2,-1,-1,-1] = true := by cbv
private theorem certificate_8_29 : scan 124 [1,-2,-2,-2,-1,-1,-1,-1] = true := by
  exact join_scan 123 [1,-2,-2,-2,-1,-1,-1,-1] [1,-2,-2,-2,1,-1,-1,-1] [1,-2,-2,-2,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_30 certificate_8_31
private theorem certificate_8_25 : scan 125 [1,-2,-2,-1,-1,-1,-1,-1] = true := by
  exact join_scan 124 [1,-2,-2,-1,-1,-1,-1,-1] [1,-2,-2,1,-1,-1,-1,-1] [1,-2,-2,-2,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_26 certificate_8_29
private theorem certificate_8_17 : scan 126 [1,-2,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 125 [1,-2,-1,-1,-1,-1,-1,-1] [1,-2,1,-1,-1,-1,-1,-1] [1,-2,-2,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_18 certificate_8_25
private theorem certificate_8_1 : scan 127 [1,-1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 126 [1,-1,-1,-1,-1,-1,-1,-1] [1,1,-1,-1,-1,-1,-1,-1] [1,-2,-1,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_2 certificate_8_17
private theorem certificate_8_36 : scan 123 [-2,1,1,1,1,-1,-1,-1] = true := by cbv
private theorem certificate_8_37 : scan 123 [-2,1,1,1,-2,-1,-1,-1] = true := by cbv
private theorem certificate_8_35 : scan 124 [-2,1,1,1,-1,-1,-1,-1] = true := by
  exact join_scan 123 [-2,1,1,1,-1,-1,-1,-1] [-2,1,1,1,1,-1,-1,-1] [-2,1,1,1,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_36 certificate_8_37
private theorem certificate_8_39 : scan 123 [-2,1,1,-2,1,-1,-1,-1] = true := by cbv
private theorem certificate_8_40 : scan 123 [-2,1,1,-2,-2,-1,-1,-1] = true := by cbv
private theorem certificate_8_38 : scan 124 [-2,1,1,-2,-1,-1,-1,-1] = true := by
  exact join_scan 123 [-2,1,1,-2,-1,-1,-1,-1] [-2,1,1,-2,1,-1,-1,-1] [-2,1,1,-2,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_39 certificate_8_40
private theorem certificate_8_34 : scan 125 [-2,1,1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 124 [-2,1,1,-1,-1,-1,-1,-1] [-2,1,1,1,-1,-1,-1,-1] [-2,1,1,-2,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_35 certificate_8_38
private theorem certificate_8_43 : scan 123 [-2,1,-2,1,1,-1,-1,-1] = true := by cbv
private theorem certificate_8_44 : scan 123 [-2,1,-2,1,-2,-1,-1,-1] = true := by cbv
private theorem certificate_8_42 : scan 124 [-2,1,-2,1,-1,-1,-1,-1] = true := by
  exact join_scan 123 [-2,1,-2,1,-1,-1,-1,-1] [-2,1,-2,1,1,-1,-1,-1] [-2,1,-2,1,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_43 certificate_8_44
private theorem certificate_8_46 : scan 123 [-2,1,-2,-2,1,-1,-1,-1] = true := by cbv
private theorem certificate_8_47 : scan 123 [-2,1,-2,-2,-2,-1,-1,-1] = true := by cbv
private theorem certificate_8_45 : scan 124 [-2,1,-2,-2,-1,-1,-1,-1] = true := by
  exact join_scan 123 [-2,1,-2,-2,-1,-1,-1,-1] [-2,1,-2,-2,1,-1,-1,-1] [-2,1,-2,-2,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_46 certificate_8_47
private theorem certificate_8_41 : scan 125 [-2,1,-2,-1,-1,-1,-1,-1] = true := by
  exact join_scan 124 [-2,1,-2,-1,-1,-1,-1,-1] [-2,1,-2,1,-1,-1,-1,-1] [-2,1,-2,-2,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_42 certificate_8_45
private theorem certificate_8_33 : scan 126 [-2,1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 125 [-2,1,-1,-1,-1,-1,-1,-1] [-2,1,1,-1,-1,-1,-1,-1] [-2,1,-2,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_34 certificate_8_41
private theorem certificate_8_51 : scan 123 [-2,-2,1,1,1,-1,-1,-1] = true := by cbv
private theorem certificate_8_52 : scan 123 [-2,-2,1,1,-2,-1,-1,-1] = true := by cbv
private theorem certificate_8_50 : scan 124 [-2,-2,1,1,-1,-1,-1,-1] = true := by
  exact join_scan 123 [-2,-2,1,1,-1,-1,-1,-1] [-2,-2,1,1,1,-1,-1,-1] [-2,-2,1,1,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_51 certificate_8_52
private theorem certificate_8_54 : scan 123 [-2,-2,1,-2,1,-1,-1,-1] = true := by cbv
private theorem certificate_8_55 : scan 123 [-2,-2,1,-2,-2,-1,-1,-1] = true := by cbv
private theorem certificate_8_53 : scan 124 [-2,-2,1,-2,-1,-1,-1,-1] = true := by
  exact join_scan 123 [-2,-2,1,-2,-1,-1,-1,-1] [-2,-2,1,-2,1,-1,-1,-1] [-2,-2,1,-2,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_54 certificate_8_55
private theorem certificate_8_49 : scan 125 [-2,-2,1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 124 [-2,-2,1,-1,-1,-1,-1,-1] [-2,-2,1,1,-1,-1,-1,-1] [-2,-2,1,-2,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_50 certificate_8_53
private theorem certificate_8_58 : scan 123 [-2,-2,-2,1,1,-1,-1,-1] = true := by cbv
private theorem certificate_8_59 : scan 123 [-2,-2,-2,1,-2,-1,-1,-1] = true := by cbv
private theorem certificate_8_57 : scan 124 [-2,-2,-2,1,-1,-1,-1,-1] = true := by
  exact join_scan 123 [-2,-2,-2,1,-1,-1,-1,-1] [-2,-2,-2,1,1,-1,-1,-1] [-2,-2,-2,1,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_58 certificate_8_59
private theorem certificate_8_60 : scan 124 [-2,-2,-2,-2,-1,-1,-1,-1] = true := by cbv
private theorem certificate_8_56 : scan 125 [-2,-2,-2,-1,-1,-1,-1,-1] = true := by
  exact join_scan 124 [-2,-2,-2,-1,-1,-1,-1,-1] [-2,-2,-2,1,-1,-1,-1,-1] [-2,-2,-2,-2,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_57 certificate_8_60
private theorem certificate_8_48 : scan 126 [-2,-2,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 125 [-2,-2,-1,-1,-1,-1,-1,-1] [-2,-2,1,-1,-1,-1,-1,-1] [-2,-2,-2,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_49 certificate_8_56
private theorem certificate_8_32 : scan 127 [-2,-1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 126 [-2,-1,-1,-1,-1,-1,-1,-1] [-2,1,-1,-1,-1,-1,-1,-1] [-2,-2,-1,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_33 certificate_8_48
theorem certificate_8_0 : scan 128 [-1,-1,-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 127 [-1,-1,-1,-1,-1,-1,-1,-1] [1,-1,-1,-1,-1,-1,-1,-1] [-2,-1,-1,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_8_1 certificate_8_32
end TribonacciEdgeCertificate
