/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction56
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction56.checked1120
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1120 : List Schedule := []

def out1121 : List Schedule := []

def out1122 : List Schedule := []

def out1124 : List Schedule := []

private theorem checkedBatch1120 :
    (decide (fastSearch 4 12 [2, 0, 3, 1, 7, 6, 5, 4] = out1120) = true) ∧
    (decide (fastSearch 4 12 [2, 0, 1, 7, 3, 6, 5, 4] = out1121) = true) ∧
    (decide (fastSearch 4 12 [0, 2, 7, 3, 1, 6, 5, 4] = out1122) = true) ∧
    (decide (fastNext 4 [0, 2, 1, 3, 7, 6, 5, 4] = [[[0, 2], [1, 3], [7], [6], [5], [4]],
      [[0, 2], [1], [3, 7], [6], [5], [4]],
      [[0], [2], [1, 3, 7], [6], [5], [4]]]) = true) ∧
    (decide (fastSearch 4 13 [2, 1, 0, 3, 7, 6, 5, 4] = out1124) = true) := by decide +kernel

theorem checked1120 : fastSearch 4 12 [2, 0, 3, 1, 7, 6, 5, 4] = out1120 :=
  of_decide_eq_true checkedBatch1120.1

theorem checked1121 : fastSearch 4 12 [2, 0, 1, 7, 3, 6, 5, 4] = out1121 :=
  of_decide_eq_true checkedBatch1120.2.1

theorem checked1122 : fastSearch 4 12 [0, 2, 7, 3, 1, 6, 5, 4] = out1122 :=
  of_decide_eq_true checkedBatch1120.2.2.1

theorem next1123 : fastNext 4 [0, 2, 1, 3, 7, 6, 5, 4] = [[[0, 2], [1, 3], [7], [6], [5], [4]], [[0, 2], [1], [3, 7], [6], [5], [4]], [[0], [2], [1, 3, 7], [6], [5], [4]]] :=
  of_decide_eq_true checkedBatch1120.2.2.2.1

theorem checked1124 : fastSearch 4 13 [2, 1, 0, 3, 7, 6, 5, 4] = out1124 :=
  of_decide_eq_true checkedBatch1120.2.2.2.2

def out1125 : List Schedule := []

def out1126 : List Schedule := []

def out1127 : List Schedule := []

def out1128 : List Schedule := []

def out1129 : List Schedule := []

private theorem checkedBatch1125 :
    (decide (fastSearch 4 12 [3, 1, 0, 2, 7, 6, 5, 4] = out1125) = true) ∧
    (decide (fastSearch 4 12 [1, 0, 3, 7, 2, 6, 5, 4] = out1126) = true) ∧
    (decide (fastSearch 4 11 [3, 0, 7, 1, 2, 6, 5, 4] = out1127) = true) ∧
    (decide (fastSearch 4 11 [3, 0, 1, 7, 6, 2, 5, 4] = out1128) = true) ∧
    (decide (fastSearch 4 11 [0, 3, 7, 1, 6, 2, 5, 4] = out1129) = true) := by decide +kernel

theorem checked1125 : fastSearch 4 12 [3, 1, 0, 2, 7, 6, 5, 4] = out1125 :=
  of_decide_eq_true checkedBatch1125.1

theorem checked1126 : fastSearch 4 12 [1, 0, 3, 7, 2, 6, 5, 4] = out1126 :=
  of_decide_eq_true checkedBatch1125.2.1

theorem checked1127 : fastSearch 4 11 [3, 0, 7, 1, 2, 6, 5, 4] = out1127 :=
  of_decide_eq_true checkedBatch1125.2.2.1

theorem checked1128 : fastSearch 4 11 [3, 0, 1, 7, 6, 2, 5, 4] = out1128 :=
  of_decide_eq_true checkedBatch1125.2.2.2.1

theorem checked1129 : fastSearch 4 11 [0, 3, 7, 1, 6, 2, 5, 4] = out1129 :=
  of_decide_eq_true checkedBatch1125.2.2.2.2

def out1132 : List Schedule := []

def out1133 : List Schedule := []

def out1134 : List Schedule := []

private theorem checkedBatch1130 :
    (decide (fastNext 4 [0, 3, 1, 7, 2, 6, 5, 4] = [[[0, 3], [1, 7], [2], [6], [5], [4]],
      [[0, 3], [1], [7], [2, 6], [5], [4]],
      [[0], [3], [1, 7], [2, 6], [5], [4]]]) = true) ∧
    (decide (fastNext 4 [0, 1, 3, 2, 7, 6, 5, 4] = [[[0, 1, 3], [2], [7], [6], [5], [4]],
      [[0, 1], [3], [2, 7], [6], [5], [4]],
      [[0], [1, 3], [2, 7], [6], [5], [4]]]) = true) ∧
    (decide (fastSearch 4 13 [1, 0, 3, 2, 7, 6, 5, 4] = out1132) = true) ∧
    (decide (fastSearch 4 13 [0, 3, 2, 1, 7, 6, 5, 4] = out1133) = true) ∧
    (decide (fastSearch 4 13 [3, 2, 1, 0, 7, 6, 5, 4] = out1134) = true) := by decide +kernel

theorem next1130 : fastNext 4 [0, 3, 1, 7, 2, 6, 5, 4] = [[[0, 3], [1, 7], [2], [6], [5], [4]], [[0, 3], [1], [7], [2, 6], [5], [4]], [[0], [3], [1, 7], [2, 6], [5], [4]]] :=
  of_decide_eq_true checkedBatch1130.1

theorem next1131 : fastNext 4 [0, 1, 3, 2, 7, 6, 5, 4] = [[[0, 1, 3], [2], [7], [6], [5], [4]], [[0, 1], [3], [2, 7], [6], [5], [4]], [[0], [1, 3], [2, 7], [6], [5], [4]]] :=
  of_decide_eq_true checkedBatch1130.2.1

theorem checked1132 : fastSearch 4 13 [1, 0, 3, 2, 7, 6, 5, 4] = out1132 :=
  of_decide_eq_true checkedBatch1130.2.2.1

theorem checked1133 : fastSearch 4 13 [0, 3, 2, 1, 7, 6, 5, 4] = out1133 :=
  of_decide_eq_true checkedBatch1130.2.2.2.1

theorem checked1134 : fastSearch 4 13 [3, 2, 1, 0, 7, 6, 5, 4] = out1134 :=
  of_decide_eq_true checkedBatch1130.2.2.2.2

def out1135 : List Schedule := []

def out1136 : List Schedule := []

def out1137 : List Schedule := []

def out1138 : List Schedule := []

def out1139 : List Schedule := []

private theorem checkedBatch1135 :
    (decide (fastSearch 4 13 [0, 1, 2, 7, 6, 5, 4, 3] = out1135) = true) ∧
    (decide (fastSearch 4 13 [1, 0, 2, 7, 6, 5, 4, 3] = out1136) = true) ∧
    (decide (fastSearch 4 13 [0, 2, 1, 7, 6, 5, 4, 3] = out1137) = true) ∧
    (decide (fastSearch 4 13 [2, 1, 0, 7, 6, 5, 4, 3] = out1138) = true) ∧
    (decide (fastSearch 4 13 [0, 1, 7, 6, 5, 4, 3, 2] = out1139) = true) := by decide +kernel

theorem checked1135 : fastSearch 4 13 [0, 1, 2, 7, 6, 5, 4, 3] = out1135 :=
  of_decide_eq_true checkedBatch1135.1

theorem checked1136 : fastSearch 4 13 [1, 0, 2, 7, 6, 5, 4, 3] = out1136 :=
  of_decide_eq_true checkedBatch1135.2.1

theorem checked1137 : fastSearch 4 13 [0, 2, 1, 7, 6, 5, 4, 3] = out1137 :=
  of_decide_eq_true checkedBatch1135.2.2.1

theorem checked1138 : fastSearch 4 13 [2, 1, 0, 7, 6, 5, 4, 3] = out1138 :=
  of_decide_eq_true checkedBatch1135.2.2.2.1

theorem checked1139 : fastSearch 4 13 [0, 1, 7, 6, 5, 4, 3, 2] = out1139 :=
  of_decide_eq_true checkedBatch1135.2.2.2.2

end MarkedDeterminantCoverage4
