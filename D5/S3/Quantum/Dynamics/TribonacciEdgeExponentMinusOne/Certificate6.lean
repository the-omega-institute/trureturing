/- GID: D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Certificate6
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Certificate6
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/MixedWordTrace.mixed_word_trace_ne_exponent_minus_one; instance=D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Certificate6.certificate_6_0
   digest: A closed kernel certificate for all allowed mixed words with 6 runs. -/

import D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.Checker

namespace TribonacciEdgeCertificate
open TribonacciEdgeReplay
set_option maxRecDepth 12000
set_option maxHeartbeats 0
private theorem certificate_6_4 : scan 124 [1,1,1,1,-1,-1] = true := by cbv
private theorem certificate_6_6 : scan 123 [1,1,1,-2,1,-1] = true := by cbv
private theorem certificate_6_7 : scan 123 [1,1,1,-2,-2,-1] = true := by cbv
private theorem certificate_6_5 : scan 124 [1,1,1,-2,-1,-1] = true := by
  exact join_scan 123 [1,1,1,-2,-1,-1] [1,1,1,-2,1,-1] [1,1,1,-2,-2,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_6 certificate_6_7
private theorem certificate_6_3 : scan 125 [1,1,1,-1,-1,-1] = true := by
  exact join_scan 124 [1,1,1,-1,-1,-1] [1,1,1,1,-1,-1] [1,1,1,-2,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_4 certificate_6_5
private theorem certificate_6_9 : scan 124 [1,1,-2,1,-1,-1] = true := by cbv
private theorem certificate_6_11 : scan 123 [1,1,-2,-2,1,-1] = true := by cbv
private theorem certificate_6_12 : scan 123 [1,1,-2,-2,-2,-1] = true := by cbv
private theorem certificate_6_10 : scan 124 [1,1,-2,-2,-1,-1] = true := by
  exact join_scan 123 [1,1,-2,-2,-1,-1] [1,1,-2,-2,1,-1] [1,1,-2,-2,-2,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_11 certificate_6_12
private theorem certificate_6_8 : scan 125 [1,1,-2,-1,-1,-1] = true := by
  exact join_scan 124 [1,1,-2,-1,-1,-1] [1,1,-2,1,-1,-1] [1,1,-2,-2,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_9 certificate_6_10
private theorem certificate_6_2 : scan 126 [1,1,-1,-1,-1,-1] = true := by
  exact join_scan 125 [1,1,-1,-1,-1,-1] [1,1,1,-1,-1,-1] [1,1,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_3 certificate_6_8
private theorem certificate_6_15 : scan 124 [1,-2,1,1,-1,-1] = true := by cbv
private theorem certificate_6_17 : scan 123 [1,-2,1,-2,1,-1] = true := by cbv
private theorem certificate_6_18 : scan 123 [1,-2,1,-2,-2,-1] = true := by cbv
private theorem certificate_6_16 : scan 124 [1,-2,1,-2,-1,-1] = true := by
  exact join_scan 123 [1,-2,1,-2,-1,-1] [1,-2,1,-2,1,-1] [1,-2,1,-2,-2,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_17 certificate_6_18
private theorem certificate_6_14 : scan 125 [1,-2,1,-1,-1,-1] = true := by
  exact join_scan 124 [1,-2,1,-1,-1,-1] [1,-2,1,1,-1,-1] [1,-2,1,-2,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_15 certificate_6_16
private theorem certificate_6_21 : scan 123 [1,-2,-2,1,1,-1] = true := by cbv
private theorem certificate_6_22 : scan 123 [1,-2,-2,1,-2,-1] = true := by cbv
private theorem certificate_6_20 : scan 124 [1,-2,-2,1,-1,-1] = true := by
  exact join_scan 123 [1,-2,-2,1,-1,-1] [1,-2,-2,1,1,-1] [1,-2,-2,1,-2,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_21 certificate_6_22
private theorem certificate_6_24 : scan 123 [1,-2,-2,-2,1,-1] = true := by cbv
private theorem certificate_6_25 : scan 123 [1,-2,-2,-2,-2,-1] = true := by cbv
private theorem certificate_6_23 : scan 124 [1,-2,-2,-2,-1,-1] = true := by
  exact join_scan 123 [1,-2,-2,-2,-1,-1] [1,-2,-2,-2,1,-1] [1,-2,-2,-2,-2,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_24 certificate_6_25
private theorem certificate_6_19 : scan 125 [1,-2,-2,-1,-1,-1] = true := by
  exact join_scan 124 [1,-2,-2,-1,-1,-1] [1,-2,-2,1,-1,-1] [1,-2,-2,-2,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_20 certificate_6_23
private theorem certificate_6_13 : scan 126 [1,-2,-1,-1,-1,-1] = true := by
  exact join_scan 125 [1,-2,-1,-1,-1,-1] [1,-2,1,-1,-1,-1] [1,-2,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_14 certificate_6_19
private theorem certificate_6_1 : scan 127 [1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 126 [1,-1,-1,-1,-1,-1] [1,1,-1,-1,-1,-1] [1,-2,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_2 certificate_6_13
private theorem certificate_6_30 : scan 123 [-2,1,1,1,1,-1] = true := by cbv
private theorem certificate_6_31 : scan 123 [-2,1,1,1,-2,-1] = true := by cbv
private theorem certificate_6_29 : scan 124 [-2,1,1,1,-1,-1] = true := by
  exact join_scan 123 [-2,1,1,1,-1,-1] [-2,1,1,1,1,-1] [-2,1,1,1,-2,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_30 certificate_6_31
private theorem certificate_6_33 : scan 123 [-2,1,1,-2,1,-1] = true := by cbv
private theorem certificate_6_34 : scan 123 [-2,1,1,-2,-2,-1] = true := by cbv
private theorem certificate_6_32 : scan 124 [-2,1,1,-2,-1,-1] = true := by
  exact join_scan 123 [-2,1,1,-2,-1,-1] [-2,1,1,-2,1,-1] [-2,1,1,-2,-2,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_33 certificate_6_34
private theorem certificate_6_28 : scan 125 [-2,1,1,-1,-1,-1] = true := by
  exact join_scan 124 [-2,1,1,-1,-1,-1] [-2,1,1,1,-1,-1] [-2,1,1,-2,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_29 certificate_6_32
private theorem certificate_6_37 : scan 123 [-2,1,-2,1,1,-1] = true := by cbv
private theorem certificate_6_38 : scan 123 [-2,1,-2,1,-2,-1] = true := by cbv
private theorem certificate_6_36 : scan 124 [-2,1,-2,1,-1,-1] = true := by
  exact join_scan 123 [-2,1,-2,1,-1,-1] [-2,1,-2,1,1,-1] [-2,1,-2,1,-2,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_37 certificate_6_38
private theorem certificate_6_40 : scan 123 [-2,1,-2,-2,1,-1] = true := by cbv
private theorem certificate_6_41 : scan 123 [-2,1,-2,-2,-2,-1] = true := by cbv
private theorem certificate_6_39 : scan 124 [-2,1,-2,-2,-1,-1] = true := by
  exact join_scan 123 [-2,1,-2,-2,-1,-1] [-2,1,-2,-2,1,-1] [-2,1,-2,-2,-2,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_40 certificate_6_41
private theorem certificate_6_35 : scan 125 [-2,1,-2,-1,-1,-1] = true := by
  exact join_scan 124 [-2,1,-2,-1,-1,-1] [-2,1,-2,1,-1,-1] [-2,1,-2,-2,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_36 certificate_6_39
private theorem certificate_6_27 : scan 126 [-2,1,-1,-1,-1,-1] = true := by
  exact join_scan 125 [-2,1,-1,-1,-1,-1] [-2,1,1,-1,-1,-1] [-2,1,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_28 certificate_6_35
private theorem certificate_6_45 : scan 123 [-2,-2,1,1,1,-1] = true := by cbv
private theorem certificate_6_46 : scan 123 [-2,-2,1,1,-2,-1] = true := by cbv
private theorem certificate_6_44 : scan 124 [-2,-2,1,1,-1,-1] = true := by
  exact join_scan 123 [-2,-2,1,1,-1,-1] [-2,-2,1,1,1,-1] [-2,-2,1,1,-2,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_45 certificate_6_46
private theorem certificate_6_48 : scan 123 [-2,-2,1,-2,1,-1] = true := by cbv
private theorem certificate_6_extra_2 : scan 120 [2,2,1,-2,-2,1] = true := by cbv
private theorem certificate_6_extra_4 : scan 119 [2,-3,1,2,-2,1] = true := by cbv
private theorem certificate_6_extra_6 : scan 118 [2,-3,1,-3,2,1] = true := by cbv
private theorem certificate_6_extra_9 : scan 116 [2,3,1,3,-3,1] = true := by cbv
private theorem certificate_6_extra_10 : scan 116 [2,3,1,-4,-3,1] = true := by cbv
private theorem certificate_6_extra_8 : scan 117 [2,3,1,-3,-3,1] = true :=
  by exact join_scan 116 [2,3,1,-3,-3,1] [2,3,1,3,-3,1] [2,3,1,-4,-3,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_9 certificate_6_extra_10
private theorem certificate_6_extra_12 : scan 116 [2,-4,1,3,-3,1] = true := by cbv
private theorem certificate_6_extra_13 : scan 116 [2,-4,1,-4,-3,1] = true := by cbv
private theorem certificate_6_extra_11 : scan 117 [2,-4,1,-3,-3,1] = true :=
  by exact join_scan 116 [2,-4,1,-3,-3,1] [2,-4,1,3,-3,1] [2,-4,1,-4,-3,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_12 certificate_6_extra_13
private theorem certificate_6_extra_7 : scan 118 [2,-3,1,-3,-3,1] = true :=
  by exact join_scan 117 [2,-3,1,-3,-3,1] [2,3,1,-3,-3,1] [2,-4,1,-3,-3,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_8 certificate_6_extra_11
private theorem certificate_6_extra_5 : scan 119 [2,-3,1,-3,-2,1] = true :=
  by exact join_scan 118 [2,-3,1,-3,-2,1] [2,-3,1,-3,2,1] [2,-3,1,-3,-3,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_6 certificate_6_extra_7
private theorem certificate_6_extra_3 : scan 120 [2,-3,1,-2,-2,1] = true :=
  by exact join_scan 119 [2,-3,1,-2,-2,1] [2,-3,1,2,-2,1] [2,-3,1,-3,-2,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_4 certificate_6_extra_5
private theorem certificate_6_extra_1 : scan 121 [2,-2,1,-2,-2,1] = true :=
  by exact join_scan 120 [2,-2,1,-2,-2,1] [2,2,1,-2,-2,1] [2,-3,1,-2,-2,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_2 certificate_6_extra_3
private theorem certificate_6_extra_16 : scan 119 [-3,2,1,2,-2,1] = true := by cbv
private theorem certificate_6_extra_18 : scan 118 [-3,2,1,-3,2,1] = true := by cbv
private theorem certificate_6_extra_21 : scan 116 [3,2,1,3,-3,1] = true := by cbv
private theorem certificate_6_extra_22 : scan 116 [3,2,1,-4,-3,1] = true := by cbv
private theorem certificate_6_extra_20 : scan 117 [3,2,1,-3,-3,1] = true :=
  by exact join_scan 116 [3,2,1,-3,-3,1] [3,2,1,3,-3,1] [3,2,1,-4,-3,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_21 certificate_6_extra_22
private theorem certificate_6_extra_24 : scan 116 [-4,2,1,3,-3,1] = true := by cbv
private theorem certificate_6_extra_25 : scan 116 [-4,2,1,-4,-3,1] = true := by cbv
private theorem certificate_6_extra_23 : scan 117 [-4,2,1,-3,-3,1] = true :=
  by exact join_scan 116 [-4,2,1,-3,-3,1] [-4,2,1,3,-3,1] [-4,2,1,-4,-3,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_24 certificate_6_extra_25
private theorem certificate_6_extra_19 : scan 118 [-3,2,1,-3,-3,1] = true :=
  by exact join_scan 117 [-3,2,1,-3,-3,1] [3,2,1,-3,-3,1] [-4,2,1,-3,-3,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_20 certificate_6_extra_23
private theorem certificate_6_extra_17 : scan 119 [-3,2,1,-3,-2,1] = true :=
  by exact join_scan 118 [-3,2,1,-3,-2,1] [-3,2,1,-3,2,1] [-3,2,1,-3,-3,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_18 certificate_6_extra_19
private theorem certificate_6_extra_15 : scan 120 [-3,2,1,-2,-2,1] = true :=
  by exact join_scan 119 [-3,2,1,-2,-2,1] [-3,2,1,2,-2,1] [-3,2,1,-3,-2,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_16 certificate_6_extra_17
private theorem certificate_6_extra_28 : scan 118 [-3,-3,1,2,2,1] = true := by cbv
private theorem certificate_6_extra_31 : scan 116 [3,3,1,2,-3,1] = true := by cbv
private theorem certificate_6_extra_32 : scan 116 [3,-4,1,2,-3,1] = true := by cbv
private theorem certificate_6_extra_30 : scan 117 [3,-3,1,2,-3,1] = true :=
  by exact join_scan 116 [3,-3,1,2,-3,1] [3,3,1,2,-3,1] [3,-4,1,2,-3,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_31 certificate_6_extra_32
private theorem certificate_6_extra_34 : scan 116 [-4,3,1,2,-3,1] = true := by cbv
private theorem certificate_6_extra_35 : scan 116 [-4,-4,1,2,-3,1] = true := by cbv
private theorem certificate_6_extra_33 : scan 117 [-4,-3,1,2,-3,1] = true :=
  by exact join_scan 116 [-4,-3,1,2,-3,1] [-4,3,1,2,-3,1] [-4,-4,1,2,-3,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_34 certificate_6_extra_35
private theorem certificate_6_extra_29 : scan 118 [-3,-3,1,2,-3,1] = true :=
  by exact join_scan 117 [-3,-3,1,2,-3,1] [3,-3,1,2,-3,1] [-4,-3,1,2,-3,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_30 certificate_6_extra_33
private theorem certificate_6_extra_27 : scan 119 [-3,-3,1,2,-2,1] = true :=
  by exact join_scan 118 [-3,-3,1,2,-2,1] [-3,-3,1,2,2,1] [-3,-3,1,2,-3,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_28 certificate_6_extra_29
private theorem certificate_6_extra_39 : scan 116 [3,3,1,-3,2,1] = true := by cbv
private theorem certificate_6_extra_40 : scan 116 [3,-4,1,-3,2,1] = true := by cbv
private theorem certificate_6_extra_38 : scan 117 [3,-3,1,-3,2,1] = true :=
  by exact join_scan 116 [3,-3,1,-3,2,1] [3,3,1,-3,2,1] [3,-4,1,-3,2,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_39 certificate_6_extra_40
private theorem certificate_6_extra_42 : scan 116 [-4,3,1,-3,2,1] = true := by cbv
private theorem certificate_6_extra_43 : scan 116 [-4,-4,1,-3,2,1] = true := by cbv
private theorem certificate_6_extra_41 : scan 117 [-4,-3,1,-3,2,1] = true :=
  by exact join_scan 116 [-4,-3,1,-3,2,1] [-4,3,1,-3,2,1] [-4,-4,1,-3,2,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_42 certificate_6_extra_43
private theorem certificate_6_extra_37 : scan 118 [-3,-3,1,-3,2,1] = true :=
  by exact join_scan 117 [-3,-3,1,-3,2,1] [3,-3,1,-3,2,1] [-4,-3,1,-3,2,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_38 certificate_6_extra_41
private theorem certificate_6_extra_46 : scan 116 [3,3,1,-3,-3,1] = true := by cbv
private theorem certificate_6_extra_47 : scan 116 [3,-4,1,-3,-3,1] = true := by cbv
private theorem certificate_6_extra_45 : scan 117 [3,-3,1,-3,-3,1] = true :=
  by exact join_scan 116 [3,-3,1,-3,-3,1] [3,3,1,-3,-3,1] [3,-4,1,-3,-3,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_46 certificate_6_extra_47
private theorem certificate_6_extra_49 : scan 116 [-4,3,1,-3,-3,1] = true := by cbv
private theorem certificate_6_extra_50 : scan 116 [-4,-4,1,-3,-3,1] = true := by cbv
private theorem certificate_6_extra_48 : scan 117 [-4,-3,1,-3,-3,1] = true :=
  by exact join_scan 116 [-4,-3,1,-3,-3,1] [-4,3,1,-3,-3,1] [-4,-4,1,-3,-3,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_49 certificate_6_extra_50
private theorem certificate_6_extra_44 : scan 118 [-3,-3,1,-3,-3,1] = true :=
  by exact join_scan 117 [-3,-3,1,-3,-3,1] [3,-3,1,-3,-3,1] [-4,-3,1,-3,-3,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_45 certificate_6_extra_48
private theorem certificate_6_extra_36 : scan 119 [-3,-3,1,-3,-2,1] = true :=
  by exact join_scan 118 [-3,-3,1,-3,-2,1] [-3,-3,1,-3,2,1] [-3,-3,1,-3,-3,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_37 certificate_6_extra_44
private theorem certificate_6_extra_26 : scan 120 [-3,-3,1,-2,-2,1] = true :=
  by exact join_scan 119 [-3,-3,1,-2,-2,1] [-3,-3,1,2,-2,1] [-3,-3,1,-3,-2,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_27 certificate_6_extra_36
private theorem certificate_6_extra_14 : scan 121 [-3,-2,1,-2,-2,1] = true :=
  by exact join_scan 120 [-3,-2,1,-2,-2,1] [-3,2,1,-2,-2,1] [-3,-3,1,-2,-2,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_15 certificate_6_extra_26
private theorem certificate_6_extra_0 : scan 122 [-2,-2,1,-2,-2,1] = true :=
  by exact join_scan 121 [-2,-2,1,-2,-2,1] [2,-2,1,-2,-2,1] [-3,-2,1,-2,-2,1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_1 certificate_6_extra_14
private theorem certificate_6_extra_56 : scan 117 [2,2,1,2,2,2] = true := by cbv
private theorem certificate_6_extra_58 : scan 116 [2,2,1,2,2,3] = true := by cbv
private theorem certificate_6_extra_59 : scan 116 [2,2,1,2,2,-4] = true := by cbv
private theorem certificate_6_extra_57 : scan 117 [2,2,1,2,2,-3] = true :=
  by exact join_scan 116 [2,2,1,2,2,-3] [2,2,1,2,2,3] [2,2,1,2,2,-4] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_58 certificate_6_extra_59
private theorem certificate_6_extra_55 : scan 118 [2,2,1,2,2,-2] = true :=
  by exact join_scan 117 [2,2,1,2,2,-2] [2,2,1,2,2,2] [2,2,1,2,2,-3] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_56 certificate_6_extra_57
private theorem certificate_6_extra_62 : scan 116 [2,2,1,2,3,2] = true := by cbv
private theorem certificate_6_extra_63 : scan 116 [2,2,1,2,-4,2] = true := by cbv
private theorem certificate_6_extra_61 : scan 117 [2,2,1,2,-3,2] = true :=
  by exact join_scan 116 [2,2,1,2,-3,2] [2,2,1,2,3,2] [2,2,1,2,-4,2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_62 certificate_6_extra_63
private theorem certificate_6_extra_64 : scan 117 [2,2,1,2,-3,-3] = true := by cbv
private theorem certificate_6_extra_60 : scan 118 [2,2,1,2,-3,-2] = true :=
  by exact join_scan 117 [2,2,1,2,-3,-2] [2,2,1,2,-3,2] [2,2,1,2,-3,-3] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_61 certificate_6_extra_64
private theorem certificate_6_extra_54 : scan 119 [2,2,1,2,-2,-2] = true :=
  by exact join_scan 118 [2,2,1,2,-2,-2] [2,2,1,2,2,-2] [2,2,1,2,-3,-2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_55 certificate_6_extra_60
private theorem certificate_6_extra_67 : scan 117 [2,2,1,-3,2,2] = true := by cbv
private theorem certificate_6_extra_69 : scan 116 [2,2,1,3,2,-3] = true := by cbv
private theorem certificate_6_extra_70 : scan 116 [2,2,1,-4,2,-3] = true := by cbv
private theorem certificate_6_extra_68 : scan 117 [2,2,1,-3,2,-3] = true :=
  by exact join_scan 116 [2,2,1,-3,2,-3] [2,2,1,3,2,-3] [2,2,1,-4,2,-3] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_69 certificate_6_extra_70
private theorem certificate_6_extra_66 : scan 118 [2,2,1,-3,2,-2] = true :=
  by exact join_scan 117 [2,2,1,-3,2,-2] [2,2,1,-3,2,2] [2,2,1,-3,2,-3] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_67 certificate_6_extra_68
private theorem certificate_6_extra_73 : scan 116 [2,2,1,3,-3,2] = true := by cbv
private theorem certificate_6_extra_74 : scan 116 [2,2,1,-4,-3,2] = true := by cbv
private theorem certificate_6_extra_72 : scan 117 [2,2,1,-3,-3,2] = true :=
  by exact join_scan 116 [2,2,1,-3,-3,2] [2,2,1,3,-3,2] [2,2,1,-4,-3,2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_73 certificate_6_extra_74
private theorem certificate_6_extra_75 : scan 117 [2,2,1,-3,-3,-3] = true := by cbv
private theorem certificate_6_extra_71 : scan 118 [2,2,1,-3,-3,-2] = true :=
  by exact join_scan 117 [2,2,1,-3,-3,-2] [2,2,1,-3,-3,2] [2,2,1,-3,-3,-3] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_72 certificate_6_extra_75
private theorem certificate_6_extra_65 : scan 119 [2,2,1,-3,-2,-2] = true :=
  by exact join_scan 118 [2,2,1,-3,-2,-2] [2,2,1,-3,2,-2] [2,2,1,-3,-3,-2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_66 certificate_6_extra_71
private theorem certificate_6_extra_53 : scan 120 [2,2,1,-2,-2,-2] = true :=
  by exact join_scan 119 [2,2,1,-2,-2,-2] [2,2,1,2,-2,-2] [2,2,1,-3,-2,-2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_54 certificate_6_extra_65
private theorem certificate_6_extra_79 : scan 117 [2,-3,1,2,2,2] = true := by cbv
private theorem certificate_6_extra_81 : scan 116 [2,3,1,2,2,-3] = true := by cbv
private theorem certificate_6_extra_82 : scan 116 [2,-4,1,2,2,-3] = true := by cbv
private theorem certificate_6_extra_80 : scan 117 [2,-3,1,2,2,-3] = true :=
  by exact join_scan 116 [2,-3,1,2,2,-3] [2,3,1,2,2,-3] [2,-4,1,2,2,-3] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_81 certificate_6_extra_82
private theorem certificate_6_extra_78 : scan 118 [2,-3,1,2,2,-2] = true :=
  by exact join_scan 117 [2,-3,1,2,2,-2] [2,-3,1,2,2,2] [2,-3,1,2,2,-3] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_79 certificate_6_extra_80
private theorem certificate_6_extra_85 : scan 116 [2,3,1,2,-3,2] = true := by cbv
private theorem certificate_6_extra_86 : scan 116 [2,-4,1,2,-3,2] = true := by cbv
private theorem certificate_6_extra_84 : scan 117 [2,-3,1,2,-3,2] = true :=
  by exact join_scan 116 [2,-3,1,2,-3,2] [2,3,1,2,-3,2] [2,-4,1,2,-3,2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_85 certificate_6_extra_86
private theorem certificate_6_extra_87 : scan 117 [2,-3,1,2,-3,-3] = true := by cbv
private theorem certificate_6_extra_83 : scan 118 [2,-3,1,2,-3,-2] = true :=
  by exact join_scan 117 [2,-3,1,2,-3,-2] [2,-3,1,2,-3,2] [2,-3,1,2,-3,-3] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_84 certificate_6_extra_87
private theorem certificate_6_extra_77 : scan 119 [2,-3,1,2,-2,-2] = true :=
  by exact join_scan 118 [2,-3,1,2,-2,-2] [2,-3,1,2,2,-2] [2,-3,1,2,-3,-2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_78 certificate_6_extra_83
private theorem certificate_6_extra_91 : scan 116 [2,3,1,-3,2,2] = true := by cbv
private theorem certificate_6_extra_92 : scan 116 [2,-4,1,-3,2,2] = true := by cbv
private theorem certificate_6_extra_90 : scan 117 [2,-3,1,-3,2,2] = true :=
  by exact join_scan 116 [2,-3,1,-3,2,2] [2,3,1,-3,2,2] [2,-4,1,-3,2,2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_91 certificate_6_extra_92
private theorem certificate_6_extra_93 : scan 117 [2,-3,1,-3,2,-3] = true := by cbv
private theorem certificate_6_extra_89 : scan 118 [2,-3,1,-3,2,-2] = true :=
  by exact join_scan 117 [2,-3,1,-3,2,-2] [2,-3,1,-3,2,2] [2,-3,1,-3,2,-3] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_90 certificate_6_extra_93
private theorem certificate_6_extra_94 : scan 118 [2,-3,1,-3,-3,-2] = true := by cbv
private theorem certificate_6_extra_88 : scan 119 [2,-3,1,-3,-2,-2] = true :=
  by exact join_scan 118 [2,-3,1,-3,-2,-2] [2,-3,1,-3,2,-2] [2,-3,1,-3,-3,-2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_89 certificate_6_extra_94
private theorem certificate_6_extra_76 : scan 120 [2,-3,1,-2,-2,-2] = true :=
  by exact join_scan 119 [2,-3,1,-2,-2,-2] [2,-3,1,2,-2,-2] [2,-3,1,-3,-2,-2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_77 certificate_6_extra_88
private theorem certificate_6_extra_52 : scan 121 [2,-2,1,-2,-2,-2] = true :=
  by exact join_scan 120 [2,-2,1,-2,-2,-2] [2,2,1,-2,-2,-2] [2,-3,1,-2,-2,-2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_53 certificate_6_extra_76
private theorem certificate_6_extra_100 : scan 116 [3,2,1,2,2,2] = true := by cbv
private theorem certificate_6_extra_101 : scan 116 [-4,2,1,2,2,2] = true := by cbv
private theorem certificate_6_extra_99 : scan 117 [-3,2,1,2,2,2] = true :=
  by exact join_scan 116 [-3,2,1,2,2,2] [3,2,1,2,2,2] [-4,2,1,2,2,2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_100 certificate_6_extra_101
private theorem certificate_6_extra_102 : scan 117 [-3,2,1,2,2,-3] = true := by cbv
private theorem certificate_6_extra_98 : scan 118 [-3,2,1,2,2,-2] = true :=
  by exact join_scan 117 [-3,2,1,2,2,-2] [-3,2,1,2,2,2] [-3,2,1,2,2,-3] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_99 certificate_6_extra_102
private theorem certificate_6_extra_103 : scan 118 [-3,2,1,2,-3,-2] = true := by cbv
private theorem certificate_6_extra_97 : scan 119 [-3,2,1,2,-2,-2] = true :=
  by exact join_scan 118 [-3,2,1,2,-2,-2] [-3,2,1,2,2,-2] [-3,2,1,2,-3,-2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_98 certificate_6_extra_103
private theorem certificate_6_extra_107 : scan 116 [3,2,1,-3,2,2] = true := by cbv
private theorem certificate_6_extra_108 : scan 116 [-4,2,1,-3,2,2] = true := by cbv
private theorem certificate_6_extra_106 : scan 117 [-3,2,1,-3,2,2] = true :=
  by exact join_scan 116 [-3,2,1,-3,2,2] [3,2,1,-3,2,2] [-4,2,1,-3,2,2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_107 certificate_6_extra_108
private theorem certificate_6_extra_109 : scan 117 [-3,2,1,-3,2,-3] = true := by cbv
private theorem certificate_6_extra_105 : scan 118 [-3,2,1,-3,2,-2] = true :=
  by exact join_scan 117 [-3,2,1,-3,2,-2] [-3,2,1,-3,2,2] [-3,2,1,-3,2,-3] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_106 certificate_6_extra_109
private theorem certificate_6_extra_110 : scan 118 [-3,2,1,-3,-3,-2] = true := by cbv
private theorem certificate_6_extra_104 : scan 119 [-3,2,1,-3,-2,-2] = true :=
  by exact join_scan 118 [-3,2,1,-3,-2,-2] [-3,2,1,-3,2,-2] [-3,2,1,-3,-3,-2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_105 certificate_6_extra_110
private theorem certificate_6_extra_96 : scan 120 [-3,2,1,-2,-2,-2] = true :=
  by exact join_scan 119 [-3,2,1,-2,-2,-2] [-3,2,1,2,-2,-2] [-3,2,1,-3,-2,-2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_97 certificate_6_extra_104
private theorem certificate_6_extra_115 : scan 116 [3,-3,1,2,2,2] = true := by cbv
private theorem certificate_6_extra_116 : scan 116 [-4,-3,1,2,2,2] = true := by cbv
private theorem certificate_6_extra_114 : scan 117 [-3,-3,1,2,2,2] = true :=
  by exact join_scan 116 [-3,-3,1,2,2,2] [3,-3,1,2,2,2] [-4,-3,1,2,2,2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_115 certificate_6_extra_116
private theorem certificate_6_extra_117 : scan 117 [-3,-3,1,2,2,-3] = true := by cbv
private theorem certificate_6_extra_113 : scan 118 [-3,-3,1,2,2,-2] = true :=
  by exact join_scan 117 [-3,-3,1,2,2,-2] [-3,-3,1,2,2,2] [-3,-3,1,2,2,-3] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_114 certificate_6_extra_117
private theorem certificate_6_extra_118 : scan 118 [-3,-3,1,2,-3,-2] = true := by cbv
private theorem certificate_6_extra_112 : scan 119 [-3,-3,1,2,-2,-2] = true :=
  by exact join_scan 118 [-3,-3,1,2,-2,-2] [-3,-3,1,2,2,-2] [-3,-3,1,2,-3,-2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_113 certificate_6_extra_118
private theorem certificate_6_extra_119 : scan 119 [-3,-3,1,-3,-2,-2] = true := by cbv
private theorem certificate_6_extra_111 : scan 120 [-3,-3,1,-2,-2,-2] = true :=
  by exact join_scan 119 [-3,-3,1,-2,-2,-2] [-3,-3,1,2,-2,-2] [-3,-3,1,-3,-2,-2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_112 certificate_6_extra_119
private theorem certificate_6_extra_95 : scan 121 [-3,-2,1,-2,-2,-2] = true :=
  by exact join_scan 120 [-3,-2,1,-2,-2,-2] [-3,2,1,-2,-2,-2] [-3,-3,1,-2,-2,-2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_96 certificate_6_extra_111
private theorem certificate_6_extra_51 : scan 122 [-2,-2,1,-2,-2,-2] = true :=
  by exact join_scan 121 [-2,-2,1,-2,-2,-2] [2,-2,1,-2,-2,-2] [-3,-2,1,-2,-2,-2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_52 certificate_6_extra_95
private theorem certificate_6_49 : scan 123 [-2,-2,1,-2,-2,-1] = true :=
  by exact join_scan 122 [-2,-2,1,-2,-2,-1] [-2,-2,1,-2,-2,1] [-2,-2,1,-2,-2,-2] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_extra_0 certificate_6_extra_51
private theorem certificate_6_47 : scan 124 [-2,-2,1,-2,-1,-1] = true := by
  exact join_scan 123 [-2,-2,1,-2,-1,-1] [-2,-2,1,-2,1,-1] [-2,-2,1,-2,-2,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_48 certificate_6_49
private theorem certificate_6_43 : scan 125 [-2,-2,1,-1,-1,-1] = true := by
  exact join_scan 124 [-2,-2,1,-1,-1,-1] [-2,-2,1,1,-1,-1] [-2,-2,1,-2,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_44 certificate_6_47
private theorem certificate_6_52 : scan 123 [-2,-2,-2,1,1,-1] = true := by cbv
private theorem certificate_6_53 : scan 123 [-2,-2,-2,1,-2,-1] = true := by cbv
private theorem certificate_6_51 : scan 124 [-2,-2,-2,1,-1,-1] = true := by
  exact join_scan 123 [-2,-2,-2,1,-1,-1] [-2,-2,-2,1,1,-1] [-2,-2,-2,1,-2,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_52 certificate_6_53
private theorem certificate_6_55 : scan 123 [-2,-2,-2,-2,1,-1] = true := by cbv
private theorem certificate_6_56 : scan 123 [-2,-2,-2,-2,-2,-1] = true := by cbv
private theorem certificate_6_54 : scan 124 [-2,-2,-2,-2,-1,-1] = true := by
  exact join_scan 123 [-2,-2,-2,-2,-1,-1] [-2,-2,-2,-2,1,-1] [-2,-2,-2,-2,-2,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_55 certificate_6_56
private theorem certificate_6_50 : scan 125 [-2,-2,-2,-1,-1,-1] = true := by
  exact join_scan 124 [-2,-2,-2,-1,-1,-1] [-2,-2,-2,1,-1,-1] [-2,-2,-2,-2,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_51 certificate_6_54
private theorem certificate_6_42 : scan 126 [-2,-2,-1,-1,-1,-1] = true := by
  exact join_scan 125 [-2,-2,-1,-1,-1,-1] [-2,-2,1,-1,-1,-1] [-2,-2,-2,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_43 certificate_6_50
private theorem certificate_6_26 : scan 127 [-2,-1,-1,-1,-1,-1] = true := by
  exact join_scan 126 [-2,-1,-1,-1,-1,-1] [-2,1,-1,-1,-1,-1] [-2,-2,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_27 certificate_6_42
theorem certificate_6_0 : scan 128 [-1,-1,-1,-1,-1,-1] = true := by
  exact join_scan 127 [-1,-1,-1,-1,-1,-1] [1,-1,-1,-1,-1,-1] [-2,-1,-1,-1,-1,-1] (by cbv) (by cbv) (by cbv) (by cbv) certificate_6_1 certificate_6_26
end TribonacciEdgeCertificate
