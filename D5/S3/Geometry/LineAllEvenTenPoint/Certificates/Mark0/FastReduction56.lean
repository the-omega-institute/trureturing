/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction56
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction56.checked1120
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1120 : List Schedule := []

def out1121 : List Schedule := []

def out1122 : List Schedule := []

def out1123 : List Schedule := []

def out1124 : List Schedule := []

private theorem checkedBatch1120 :
    (decide (fastSearch 0 10 [0, 1, 4, 6, 7, 3, 2, 5] = out1120) = true) ∧
    (decide (fastSearch 0 10 [1, 0, 4, 6, 7, 3, 2, 5] = out1121) = true) ∧
    (decide (fastSearch 0 10 [4, 1, 0, 6, 7, 3, 2, 5] = out1122) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 4, 1, 7, 3, 2, 5] = out1123) = true) ∧
    (decide (fastSearch 0 10 [6, 4, 1, 0, 7, 3, 2, 5] = out1124) = true) := by decide +kernel

theorem checked1120 : fastSearch 0 10 [0, 1, 4, 6, 7, 3, 2, 5] = out1120 :=
  of_decide_eq_true checkedBatch1120.1

theorem checked1121 : fastSearch 0 10 [1, 0, 4, 6, 7, 3, 2, 5] = out1121 :=
  of_decide_eq_true checkedBatch1120.2.1

theorem checked1122 : fastSearch 0 10 [4, 1, 0, 6, 7, 3, 2, 5] = out1122 :=
  of_decide_eq_true checkedBatch1120.2.2.1

theorem checked1123 : fastSearch 0 10 [0, 6, 4, 1, 7, 3, 2, 5] = out1123 :=
  of_decide_eq_true checkedBatch1120.2.2.2.1

theorem checked1124 : fastSearch 0 10 [6, 4, 1, 0, 7, 3, 2, 5] = out1124 :=
  of_decide_eq_true checkedBatch1120.2.2.2.2

def out1126 : List Schedule := []

def out1127 : List Schedule := []

def out1128 : List Schedule := []

def out1129 : List Schedule := []

private theorem checkedBatch1125 :
    (decide (fastNext 0 [0, 1, 4, 6, 2, 3, 7, 5] = [[[0], [1, 4, 6], [2], [3], [7], [5]],
      [[0], [1, 4], [6], [2, 3], [7], [5]],
      [[0], [1], [4, 6], [2, 3], [7], [5]],
      [[0, 1, 4, 6], [2, 3], [7], [5]],
      [[0], [1, 4], [6], [2], [3, 7], [5]],
      [[0], [1], [4, 6], [2], [3, 7], [5]],
      [[0, 1, 4, 6], [2], [3, 7], [5]],
      [[0], [1], [4], [6], [2, 3, 7], [5]],
      [[0, 1], [4], [6], [2, 3, 7], [5]],
      [[0, 1, 4], [6], [2, 3, 7], [5]],
      [[0], [1, 4, 6], [2, 3, 7], [5]],
      [[0, 1, 4, 6], [2, 3, 7], [5]]]) = true) ∧
    (decide (fastSearch 0 11 [4, 1, 0, 6, 2, 3, 7, 5] = out1126) = true) ∧
    (decide (fastSearch 0 11 [0, 1, 4, 2, 6, 7, 5, 3] = out1127) = true) ∧
    (decide (fastSearch 0 11 [1, 0, 4, 2, 6, 7, 5, 3] = out1128) = true) ∧
    (decide (fastSearch 0 11 [4, 1, 0, 2, 6, 7, 5, 3] = out1129) = true) := by decide +kernel

theorem next1125 : fastNext 0 [0, 1, 4, 6, 2, 3, 7, 5] = [[[0], [1, 4, 6], [2], [3], [7], [5]], [[0], [1, 4], [6], [2, 3], [7], [5]], [[0], [1], [4, 6], [2, 3], [7], [5]], [[0, 1, 4, 6], [2, 3], [7], [5]], [[0], [1, 4], [6], [2], [3, 7], [5]], [[0], [1], [4, 6], [2], [3, 7], [5]], [[0, 1, 4, 6], [2], [3, 7], [5]], [[0], [1], [4], [6], [2, 3, 7], [5]], [[0, 1], [4], [6], [2, 3, 7], [5]], [[0, 1, 4], [6], [2, 3, 7], [5]], [[0], [1, 4, 6], [2, 3, 7], [5]], [[0, 1, 4, 6], [2, 3, 7], [5]]] :=
  of_decide_eq_true checkedBatch1125.1

theorem checked1126 : fastSearch 0 11 [4, 1, 0, 6, 2, 3, 7, 5] = out1126 :=
  of_decide_eq_true checkedBatch1125.2.1

theorem checked1127 : fastSearch 0 11 [0, 1, 4, 2, 6, 7, 5, 3] = out1127 :=
  of_decide_eq_true checkedBatch1125.2.2.1

theorem checked1128 : fastSearch 0 11 [1, 0, 4, 2, 6, 7, 5, 3] = out1128 :=
  of_decide_eq_true checkedBatch1125.2.2.2.1

theorem checked1129 : fastSearch 0 11 [4, 1, 0, 2, 6, 7, 5, 3] = out1129 :=
  of_decide_eq_true checkedBatch1125.2.2.2.2

def out1130 : List Schedule := []

def out1131 : List Schedule := []

def out1133 : List Schedule := []

def out1134 : List Schedule := []

private theorem checkedBatch1130 :
    (decide (fastSearch 0 11 [0, 4, 1, 6, 2, 7, 5, 3] = out1130) = true) ∧
    (decide (fastSearch 0 11 [4, 1, 0, 6, 2, 7, 5, 3] = out1131) = true) ∧
    (decide (fastNext 0 [0, 1, 4, 2, 6, 3, 5, 7] = [[[0], [1, 4], [2, 6], [3], [5], [7]],
      [[0], [1, 4], [2], [6], [3, 5], [7]],
      [[0], [1], [4], [2, 6], [3, 5], [7]],
      [[0, 1, 4], [2, 6], [3, 5], [7]],
      [[0], [1, 4], [2], [6], [3], [5, 7]],
      [[0], [1], [4], [2, 6], [3], [5, 7]],
      [[0, 1, 4], [2, 6], [3], [5, 7]],
      [[0], [1], [4], [2], [6], [3, 5, 7]],
      [[0, 1], [4], [2], [6], [3, 5, 7]],
      [[0, 1, 4], [2], [6], [3, 5, 7]],
      [[0], [1, 4], [2, 6], [3, 5, 7]],
      [[0, 1, 4], [2, 6], [3, 5, 7]]]) = true) ∧
    (decide (fastSearch 0 12 [4, 2, 1, 0, 6, 3, 5, 7] = out1133) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 1, 3, 2, 6, 7, 5] = out1134) = true) := by decide +kernel

theorem checked1130 : fastSearch 0 11 [0, 4, 1, 6, 2, 7, 5, 3] = out1130 :=
  of_decide_eq_true checkedBatch1130.1

theorem checked1131 : fastSearch 0 11 [4, 1, 0, 6, 2, 7, 5, 3] = out1131 :=
  of_decide_eq_true checkedBatch1130.2.1

theorem next1132 : fastNext 0 [0, 1, 4, 2, 6, 3, 5, 7] = [[[0], [1, 4], [2, 6], [3], [5], [7]], [[0], [1, 4], [2], [6], [3, 5], [7]], [[0], [1], [4], [2, 6], [3, 5], [7]], [[0, 1, 4], [2, 6], [3, 5], [7]], [[0], [1, 4], [2], [6], [3], [5, 7]], [[0], [1], [4], [2, 6], [3], [5, 7]], [[0, 1, 4], [2, 6], [3], [5, 7]], [[0], [1], [4], [2], [6], [3, 5, 7]], [[0, 1], [4], [2], [6], [3, 5, 7]], [[0, 1, 4], [2], [6], [3, 5, 7]], [[0], [1, 4], [2, 6], [3, 5, 7]], [[0, 1, 4], [2, 6], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch1130.2.2.1

theorem checked1133 : fastSearch 0 12 [4, 2, 1, 0, 6, 3, 5, 7] = out1133 :=
  of_decide_eq_true checkedBatch1130.2.2.2.1

theorem checked1134 : fastSearch 0 11 [0, 4, 1, 3, 2, 6, 7, 5] = out1134 :=
  of_decide_eq_true checkedBatch1130.2.2.2.2

def out1135 : List Schedule := []

def out1136 : List Schedule := []

def out1137 : List Schedule := []

def out1138 : List Schedule := []

def out1139 : List Schedule := []

private theorem checkedBatch1135 :
    (decide (fastSearch 0 11 [0, 1, 4, 6, 3, 2, 7, 5] = out1135) = true) ∧
    (decide (fastSearch 0 11 [1, 0, 4, 6, 3, 2, 7, 5] = out1136) = true) ∧
    (decide (fastSearch 0 11 [4, 1, 0, 6, 3, 2, 7, 5] = out1137) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 1, 2, 3, 7, 6, 5] = out1138) = true) ∧
    (decide (fastSearch 0 11 [4, 1, 0, 3, 2, 7, 6, 5] = out1139) = true) := by decide +kernel

theorem checked1135 : fastSearch 0 11 [0, 1, 4, 6, 3, 2, 7, 5] = out1135 :=
  of_decide_eq_true checkedBatch1135.1

theorem checked1136 : fastSearch 0 11 [1, 0, 4, 6, 3, 2, 7, 5] = out1136 :=
  of_decide_eq_true checkedBatch1135.2.1

theorem checked1137 : fastSearch 0 11 [4, 1, 0, 6, 3, 2, 7, 5] = out1137 :=
  of_decide_eq_true checkedBatch1135.2.2.1

theorem checked1138 : fastSearch 0 11 [0, 4, 1, 2, 3, 7, 6, 5] = out1138 :=
  of_decide_eq_true checkedBatch1135.2.2.2.1

theorem checked1139 : fastSearch 0 11 [4, 1, 0, 3, 2, 7, 6, 5] = out1139 :=
  of_decide_eq_true checkedBatch1135.2.2.2.2

end MarkedDeterminantCoverage0
