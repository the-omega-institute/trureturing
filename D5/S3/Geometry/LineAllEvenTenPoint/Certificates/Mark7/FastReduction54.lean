/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction54
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction54.next1080
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1081 : List Schedule := []

def out1082 : List Schedule := []

def out1083 : List Schedule := []

def out1084 : List Schedule := []

private theorem checkedBatch1080 :
    (decide (fastNext 7 [1, 0, 3, 5, 2, 4, 6, 7] = [[[1], [0, 3, 5], [2], [4], [6], [7]],
      [[1], [0, 3], [5], [2, 4], [6], [7]],
      [[1], [0], [3, 5], [2, 4], [6], [7]],
      [[1], [0, 3], [5], [2], [4, 6], [7]],
      [[1], [0], [3, 5], [2], [4, 6], [7]],
      [[1], [0], [3], [5], [2, 4, 6], [7]],
      [[1], [0, 3, 5], [2, 4, 6], [7]],
      [[1], [0, 3, 5], [2], [4], [6, 7]],
      [[1], [0, 3, 5], [2], [4, 6, 7]],
      [[1], [0, 3], [5], [2, 4, 6, 7]],
      [[1], [0], [3, 5], [2, 4, 6, 7]],
      [[1], [0, 3, 5], [2, 4, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [3, 5, 0, 2, 1, 4, 6, 7] = out1081) = true) ∧
    (decide (fastSearch 7 10 [3, 5, 0, 1, 4, 2, 6, 7] = out1082) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 5, 4, 2, 1, 6, 7] = out1083) = true) ∧
    (decide (fastSearch 7 10 [3, 5, 0, 1, 2, 6, 4, 7] = out1084) = true) := by decide +kernel

theorem next1080 : fastNext 7 [1, 0, 3, 5, 2, 4, 6, 7] = [[[1], [0, 3, 5], [2], [4], [6], [7]], [[1], [0, 3], [5], [2, 4], [6], [7]], [[1], [0], [3, 5], [2, 4], [6], [7]], [[1], [0, 3], [5], [2], [4, 6], [7]], [[1], [0], [3, 5], [2], [4, 6], [7]], [[1], [0], [3], [5], [2, 4, 6], [7]], [[1], [0, 3, 5], [2, 4, 6], [7]], [[1], [0, 3, 5], [2], [4], [6, 7]], [[1], [0, 3, 5], [2], [4, 6, 7]], [[1], [0, 3], [5], [2, 4, 6, 7]], [[1], [0], [3, 5], [2, 4, 6, 7]], [[1], [0, 3, 5], [2, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch1080.1

theorem checked1081 : fastSearch 7 10 [3, 5, 0, 2, 1, 4, 6, 7] = out1081 :=
  of_decide_eq_true checkedBatch1080.2.1

theorem checked1082 : fastSearch 7 10 [3, 5, 0, 1, 4, 2, 6, 7] = out1082 :=
  of_decide_eq_true checkedBatch1080.2.2.1

theorem checked1083 : fastSearch 7 10 [3, 0, 5, 4, 2, 1, 6, 7] = out1083 :=
  of_decide_eq_true checkedBatch1080.2.2.2.1

theorem checked1084 : fastSearch 7 10 [3, 5, 0, 1, 2, 6, 4, 7] = out1084 :=
  of_decide_eq_true checkedBatch1080.2.2.2.2

def out1085 : List Schedule := []

def out1086 : List Schedule := []

def out1087 : List Schedule := []

def out1088 : List Schedule := []

def out1089 : List Schedule := []

private theorem checkedBatch1085 :
    (decide (fastSearch 7 10 [3, 0, 5, 1, 6, 4, 2, 7] = out1085) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 5, 4, 2, 1, 7, 6] = out1086) = true) ∧
    (decide (fastSearch 7 10 [3, 5, 0, 2, 1, 7, 6, 4] = out1087) = true) ∧
    (decide (fastSearch 7 10 [3, 5, 0, 1, 7, 6, 4, 2] = out1088) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 5, 7, 6, 4, 2, 1] = out1089) = true) := by decide +kernel

theorem checked1085 : fastSearch 7 10 [3, 0, 5, 1, 6, 4, 2, 7] = out1085 :=
  of_decide_eq_true checkedBatch1085.1

theorem checked1086 : fastSearch 7 10 [3, 0, 5, 4, 2, 1, 7, 6] = out1086 :=
  of_decide_eq_true checkedBatch1085.2.1

theorem checked1087 : fastSearch 7 10 [3, 5, 0, 2, 1, 7, 6, 4] = out1087 :=
  of_decide_eq_true checkedBatch1085.2.2.1

theorem checked1088 : fastSearch 7 10 [3, 5, 0, 1, 7, 6, 4, 2] = out1088 :=
  of_decide_eq_true checkedBatch1085.2.2.2.1

theorem checked1089 : fastSearch 7 10 [3, 0, 5, 7, 6, 4, 2, 1] = out1089 :=
  of_decide_eq_true checkedBatch1085.2.2.2.2

def out1090 : List Schedule := []

def out1092 : List Schedule := []

def out1093 : List Schedule := []

def out1094 : List Schedule := []

private theorem checkedBatch1090 :
    (decide (fastSearch 7 10 [3, 5, 0, 7, 6, 4, 2, 1] = out1090) = true) ∧
    (decide (fastNext 7 [3, 0, 5, 1, 2, 4, 6, 7] = [[[3], [0, 5], [1, 2], [4], [6], [7]],
      [[3], [0, 5], [1], [2, 4], [6], [7]],
      [[3], [0], [5], [1, 2, 4], [6], [7]],
      [[3], [0, 5], [1], [2], [4, 6], [7]],
      [[3], [0], [5], [1, 2], [4, 6], [7]],
      [[3], [0], [5], [1], [2, 4, 6], [7]],
      [[3], [0], [5], [1, 2, 4], [6, 7]],
      [[3], [0, 5], [1, 2], [4, 6, 7]],
      [[3], [0, 5], [1], [2, 4, 6, 7]],
      [[3], [0], [5], [1, 2, 4, 6, 7]],
      [[3], [0, 5], [1, 2, 4, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [3, 5, 1, 0, 4, 2, 6, 7] = out1092) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 5, 1, 4, 6, 2, 7] = out1093) = true) ∧
    (decide (fastSearch 7 10 [3, 5, 1, 0, 4, 2, 7, 6] = out1094) = true) := by decide +kernel

theorem checked1090 : fastSearch 7 10 [3, 5, 0, 7, 6, 4, 2, 1] = out1090 :=
  of_decide_eq_true checkedBatch1090.1

theorem next1091 : fastNext 7 [3, 0, 5, 1, 2, 4, 6, 7] = [[[3], [0, 5], [1, 2], [4], [6], [7]], [[3], [0, 5], [1], [2, 4], [6], [7]], [[3], [0], [5], [1, 2, 4], [6], [7]], [[3], [0, 5], [1], [2], [4, 6], [7]], [[3], [0], [5], [1, 2], [4, 6], [7]], [[3], [0], [5], [1], [2, 4, 6], [7]], [[3], [0], [5], [1, 2, 4], [6, 7]], [[3], [0, 5], [1, 2], [4, 6, 7]], [[3], [0, 5], [1], [2, 4, 6, 7]], [[3], [0], [5], [1, 2, 4, 6, 7]], [[3], [0, 5], [1, 2, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch1090.2.1

theorem checked1092 : fastSearch 7 10 [3, 5, 1, 0, 4, 2, 6, 7] = out1092 :=
  of_decide_eq_true checkedBatch1090.2.2.1

theorem checked1093 : fastSearch 7 10 [3, 0, 5, 1, 4, 6, 2, 7] = out1093 :=
  of_decide_eq_true checkedBatch1090.2.2.2.1

theorem checked1094 : fastSearch 7 10 [3, 5, 1, 0, 4, 2, 7, 6] = out1094 :=
  of_decide_eq_true checkedBatch1090.2.2.2.2

def out1095 : List Schedule := []

def out1097 : List Schedule := []

def out1098 : List Schedule := []

def out1099 : List Schedule := []

private theorem checkedBatch1095 :
    (decide (fastSearch 7 10 [3, 5, 1, 0, 4, 7, 6, 2] = out1095) = true) ∧
    (decide (fastNext 7 [3, 0, 1, 5, 4, 2, 6, 7] = [[[3], [0, 1, 5], [4], [2], [6], [7]],
      [[3], [0, 1], [5], [4], [2, 6], [7]],
      [[3], [0], [1, 5], [4], [2, 6], [7]],
      [[3], [0, 1, 5], [4], [2], [6, 7]],
      [[3], [0, 1, 5], [4], [2, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [5, 3, 0, 1, 4, 2, 6, 7] = out1097) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 5, 4, 1, 2, 6, 7] = out1098) = true) ∧
    (decide (fastSearch 7 10 [0, 5, 3, 4, 1, 2, 6, 7] = out1099) = true) := by decide +kernel

theorem checked1095 : fastSearch 7 10 [3, 5, 1, 0, 4, 7, 6, 2] = out1095 :=
  of_decide_eq_true checkedBatch1095.1

theorem next1096 : fastNext 7 [3, 0, 1, 5, 4, 2, 6, 7] = [[[3], [0, 1, 5], [4], [2], [6], [7]], [[3], [0, 1], [5], [4], [2, 6], [7]], [[3], [0], [1, 5], [4], [2, 6], [7]], [[3], [0, 1, 5], [4], [2], [6, 7]], [[3], [0, 1, 5], [4], [2, 6, 7]]] :=
  of_decide_eq_true checkedBatch1095.2.1

theorem checked1097 : fastSearch 7 10 [5, 3, 0, 1, 4, 2, 6, 7] = out1097 :=
  of_decide_eq_true checkedBatch1095.2.2.1

theorem checked1098 : fastSearch 7 10 [3, 0, 5, 4, 1, 2, 6, 7] = out1098 :=
  of_decide_eq_true checkedBatch1095.2.2.2.1

theorem checked1099 : fastSearch 7 10 [0, 5, 3, 4, 1, 2, 6, 7] = out1099 :=
  of_decide_eq_true checkedBatch1095.2.2.2.2

end MarkedDeterminantCoverage7
