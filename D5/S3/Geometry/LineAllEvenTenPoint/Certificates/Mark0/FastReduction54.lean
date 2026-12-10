/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction54
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction54.checked1080
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1080 : List Schedule := []

def out1082 : List Schedule := []

def out1083 : List Schedule := []

def out1084 : List Schedule := []

private theorem checkedBatch1080 :
    (decide (fastSearch 0 10 [0, 4, 1, 6, 2, 5, 7, 3] = out1080) = true) ∧
    (decide (fastNext 0 [0, 4, 1, 2, 6, 5, 3, 7] = [[[0], [4], [1, 2, 6], [5], [3], [7]],
      [[0, 4], [1, 2, 6], [5], [3], [7]],
      [[0], [4], [1, 2], [6], [5], [3, 7]],
      [[0], [4], [1], [2, 6], [5], [3, 7]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 4, 1, 2, 5, 3, 7] = out1082) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 1, 6, 5, 2, 3, 7] = out1083) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 6, 4, 5, 2, 3, 7] = out1084) = true) := by decide +kernel

theorem checked1080 : fastSearch 0 10 [0, 4, 1, 6, 2, 5, 7, 3] = out1080 :=
  of_decide_eq_true checkedBatch1080.1

theorem next1081 : fastNext 0 [0, 4, 1, 2, 6, 5, 3, 7] = [[[0], [4], [1, 2, 6], [5], [3], [7]], [[0, 4], [1, 2, 6], [5], [3], [7]], [[0], [4], [1, 2], [6], [5], [3, 7]], [[0], [4], [1], [2, 6], [5], [3, 7]]] :=
  of_decide_eq_true checkedBatch1080.2.1

theorem checked1082 : fastSearch 0 10 [0, 6, 4, 1, 2, 5, 3, 7] = out1082 :=
  of_decide_eq_true checkedBatch1080.2.2.1

theorem checked1083 : fastSearch 0 10 [0, 4, 1, 6, 5, 2, 3, 7] = out1083 :=
  of_decide_eq_true checkedBatch1080.2.2.2.1

theorem checked1084 : fastSearch 0 10 [0, 1, 6, 4, 5, 2, 3, 7] = out1084 :=
  of_decide_eq_true checkedBatch1080.2.2.2.2

def out1085 : List Schedule := []

def out1086 : List Schedule := []

def out1087 : List Schedule := []

def out1088 : List Schedule := []

def out1089 : List Schedule := []

private theorem checkedBatch1085 :
    (decide (fastSearch 0 10 [6, 4, 1, 0, 5, 2, 3, 7] = out1085) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 6, 4, 2, 5, 7, 3] = out1086) = true) ∧
    (decide (fastSearch 0 10 [6, 4, 1, 0, 2, 5, 7, 3] = out1087) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 4, 6, 5, 2, 7, 3] = out1088) = true) ∧
    (decide (fastSearch 0 10 [4, 1, 0, 6, 5, 2, 7, 3] = out1089) = true) := by decide +kernel

theorem checked1085 : fastSearch 0 10 [6, 4, 1, 0, 5, 2, 3, 7] = out1085 :=
  of_decide_eq_true checkedBatch1085.1

theorem checked1086 : fastSearch 0 10 [0, 1, 6, 4, 2, 5, 7, 3] = out1086 :=
  of_decide_eq_true checkedBatch1085.2.1

theorem checked1087 : fastSearch 0 10 [6, 4, 1, 0, 2, 5, 7, 3] = out1087 :=
  of_decide_eq_true checkedBatch1085.2.2.1

theorem checked1088 : fastSearch 0 10 [0, 1, 4, 6, 5, 2, 7, 3] = out1088 :=
  of_decide_eq_true checkedBatch1085.2.2.2.1

theorem checked1089 : fastSearch 0 10 [4, 1, 0, 6, 5, 2, 7, 3] = out1089 :=
  of_decide_eq_true checkedBatch1085.2.2.2.2

def out1090 : List Schedule := []

def out1091 : List Schedule := []

def out1092 : List Schedule := []

def out1094 : List Schedule := []

private theorem checkedBatch1090 :
    (decide (fastSearch 0 10 [1, 0, 6, 4, 5, 2, 7, 3] = out1090) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 4, 1, 5, 2, 7, 3] = out1091) = true) ∧
    (decide (fastSearch 0 10 [6, 4, 1, 0, 5, 2, 7, 3] = out1092) = true) ∧
    (decide (fastNext 0 [0, 1, 4, 6, 2, 5, 3, 7] = [[[0], [1, 4, 6], [2], [5], [3], [7]],
      [[0], [1, 4], [6], [2, 5], [3], [7]],
      [[0], [1], [4, 6], [2, 5], [3], [7]],
      [[0, 1, 4, 6], [2, 5], [3], [7]],
      [[0], [1, 4], [6], [2], [5], [3, 7]],
      [[0], [1], [4, 6], [2], [5], [3, 7]],
      [[0, 1, 4, 6], [2], [5], [3, 7]],
      [[0], [1], [4], [6], [2, 5], [3, 7]],
      [[0, 1, 4], [6], [2, 5], [3, 7]],
      [[0, 1], [4, 6], [2, 5], [3, 7]],
      [[0], [1, 4, 6], [2, 5], [3, 7]],
      [[0, 1, 4, 6], [2, 5], [3, 7]]]) = true) ∧
    (decide (fastSearch 0 11 [4, 1, 0, 6, 2, 5, 3, 7] = out1094) = true) := by decide +kernel

theorem checked1090 : fastSearch 0 10 [1, 0, 6, 4, 5, 2, 7, 3] = out1090 :=
  of_decide_eq_true checkedBatch1090.1

theorem checked1091 : fastSearch 0 10 [0, 6, 4, 1, 5, 2, 7, 3] = out1091 :=
  of_decide_eq_true checkedBatch1090.2.1

theorem checked1092 : fastSearch 0 10 [6, 4, 1, 0, 5, 2, 7, 3] = out1092 :=
  of_decide_eq_true checkedBatch1090.2.2.1

theorem next1093 : fastNext 0 [0, 1, 4, 6, 2, 5, 3, 7] = [[[0], [1, 4, 6], [2], [5], [3], [7]], [[0], [1, 4], [6], [2, 5], [3], [7]], [[0], [1], [4, 6], [2, 5], [3], [7]], [[0, 1, 4, 6], [2, 5], [3], [7]], [[0], [1, 4], [6], [2], [5], [3, 7]], [[0], [1], [4, 6], [2], [5], [3, 7]], [[0, 1, 4, 6], [2], [5], [3, 7]], [[0], [1], [4], [6], [2, 5], [3, 7]], [[0, 1, 4], [6], [2, 5], [3, 7]], [[0, 1], [4, 6], [2, 5], [3, 7]], [[0], [1, 4, 6], [2, 5], [3, 7]], [[0, 1, 4, 6], [2, 5], [3, 7]]] :=
  of_decide_eq_true checkedBatch1090.2.2.2.1

theorem checked1094 : fastSearch 0 11 [4, 1, 0, 6, 2, 5, 3, 7] = out1094 :=
  of_decide_eq_true checkedBatch1090.2.2.2.2

def out1095 : List Schedule := []

def out1096 : List Schedule := []

def out1097 : List Schedule := []

def out1098 : List Schedule := []

def out1099 : List Schedule := []

private theorem checkedBatch1095 :
    (decide (fastSearch 0 10 [0, 4, 6, 2, 1, 3, 7, 5] = out1095) = true) ∧
    (decide (fastSearch 0 10 [4, 0, 6, 2, 1, 3, 7, 5] = out1096) = true) ∧
    (decide (fastSearch 0 8 [0, 6, 4, 7, 1, 2, 3, 5] = out1097) = true) ∧
    (decide (fastSearch 0 8 [0, 6, 4, 1, 7, 3, 2, 5] = out1098) = true) ∧
    (decide (fastSearch 0 8 [0, 4, 6, 7, 1, 3, 2, 5] = out1099) = true) := by decide +kernel

theorem checked1095 : fastSearch 0 10 [0, 4, 6, 2, 1, 3, 7, 5] = out1095 :=
  of_decide_eq_true checkedBatch1095.1

theorem checked1096 : fastSearch 0 10 [4, 0, 6, 2, 1, 3, 7, 5] = out1096 :=
  of_decide_eq_true checkedBatch1095.2.1

theorem checked1097 : fastSearch 0 8 [0, 6, 4, 7, 1, 2, 3, 5] = out1097 :=
  of_decide_eq_true checkedBatch1095.2.2.1

theorem checked1098 : fastSearch 0 8 [0, 6, 4, 1, 7, 3, 2, 5] = out1098 :=
  of_decide_eq_true checkedBatch1095.2.2.2.1

theorem checked1099 : fastSearch 0 8 [0, 4, 6, 7, 1, 3, 2, 5] = out1099 :=
  of_decide_eq_true checkedBatch1095.2.2.2.2

end MarkedDeterminantCoverage0
