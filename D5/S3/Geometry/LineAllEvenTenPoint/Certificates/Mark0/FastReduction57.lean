/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction57
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction57.checked1140
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1140 : List Schedule := []

def out1141 : List Schedule := []

def out1142 : List Schedule := []

def out1143 : List Schedule := []

def out1144 : List Schedule := []

private theorem checkedBatch1140 :
    (decide (fastSearch 0 11 [0, 1, 4, 2, 7, 6, 3, 5] = out1140) = true) ∧
    (decide (fastSearch 0 11 [1, 0, 4, 2, 7, 6, 3, 5] = out1141) = true) ∧
    (decide (fastSearch 0 11 [4, 1, 0, 2, 7, 6, 3, 5] = out1142) = true) ∧
    (decide (fastSearch 0 11 [1, 0, 4, 7, 6, 3, 2, 5] = out1143) = true) ∧
    (decide (fastSearch 0 11 [4, 1, 0, 7, 6, 3, 2, 5] = out1144) = true) := by decide +kernel

theorem checked1140 : fastSearch 0 11 [0, 1, 4, 2, 7, 6, 3, 5] = out1140 :=
  of_decide_eq_true checkedBatch1140.1

theorem checked1141 : fastSearch 0 11 [1, 0, 4, 2, 7, 6, 3, 5] = out1141 :=
  of_decide_eq_true checkedBatch1140.2.1

theorem checked1142 : fastSearch 0 11 [4, 1, 0, 2, 7, 6, 3, 5] = out1142 :=
  of_decide_eq_true checkedBatch1140.2.2.1

theorem checked1143 : fastSearch 0 11 [1, 0, 4, 7, 6, 3, 2, 5] = out1143 :=
  of_decide_eq_true checkedBatch1140.2.2.2.1

theorem checked1144 : fastSearch 0 11 [4, 1, 0, 7, 6, 3, 2, 5] = out1144 :=
  of_decide_eq_true checkedBatch1140.2.2.2.2

def out1146 : List Schedule := []

def out1147 : List Schedule := []

def out1148 : List Schedule := []

def out1149 : List Schedule := []

private theorem checkedBatch1145 :
    (decide (fastNext 0 [0, 1, 4, 2, 3, 6, 7, 5] = [[[0], [1, 4], [2, 3], [6], [7], [5]],
      [[0], [1, 4], [2], [3, 6], [7], [5]],
      [[0], [1], [4], [2, 3, 6], [7], [5]],
      [[0, 1], [4], [2, 3, 6], [7], [5]],
      [[0, 1, 4], [2, 3, 6], [7], [5]],
      [[0], [1, 4], [2], [3], [6, 7], [5]],
      [[0], [1], [4], [2, 3], [6, 7], [5]],
      [[0, 1, 4], [2, 3], [6, 7], [5]],
      [[0], [1], [4], [2], [3, 6, 7], [5]],
      [[0, 1], [4], [2], [3, 6, 7], [5]],
      [[0, 1, 4], [2], [3, 6, 7], [5]],
      [[0, 1], [4], [2, 3, 6, 7], [5]],
      [[0, 1, 4], [2, 3, 6, 7], [5]]]) = true) ∧
    (decide (fastSearch 0 12 [4, 2, 1, 0, 3, 6, 7, 5] = out1146) = true) ∧
    (decide (fastSearch 0 11 [0, 1, 6, 4, 2, 3, 7, 5] = out1147) = true) ∧
    (decide (fastSearch 0 11 [1, 0, 6, 4, 2, 3, 7, 5] = out1148) = true) ∧
    (decide (fastSearch 0 11 [6, 4, 2, 1, 0, 3, 7, 5] = out1149) = true) := by decide +kernel

theorem next1145 : fastNext 0 [0, 1, 4, 2, 3, 6, 7, 5] = [[[0], [1, 4], [2, 3], [6], [7], [5]], [[0], [1, 4], [2], [3, 6], [7], [5]], [[0], [1], [4], [2, 3, 6], [7], [5]], [[0, 1], [4], [2, 3, 6], [7], [5]], [[0, 1, 4], [2, 3, 6], [7], [5]], [[0], [1, 4], [2], [3], [6, 7], [5]], [[0], [1], [4], [2, 3], [6, 7], [5]], [[0, 1, 4], [2, 3], [6, 7], [5]], [[0], [1], [4], [2], [3, 6, 7], [5]], [[0, 1], [4], [2], [3, 6, 7], [5]], [[0, 1, 4], [2], [3, 6, 7], [5]], [[0, 1], [4], [2, 3, 6, 7], [5]], [[0, 1, 4], [2, 3, 6, 7], [5]]] :=
  of_decide_eq_true checkedBatch1145.1

theorem checked1146 : fastSearch 0 12 [4, 2, 1, 0, 3, 6, 7, 5] = out1146 :=
  of_decide_eq_true checkedBatch1145.2.1

theorem checked1147 : fastSearch 0 11 [0, 1, 6, 4, 2, 3, 7, 5] = out1147 :=
  of_decide_eq_true checkedBatch1145.2.2.1

theorem checked1148 : fastSearch 0 11 [1, 0, 6, 4, 2, 3, 7, 5] = out1148 :=
  of_decide_eq_true checkedBatch1145.2.2.2.1

theorem checked1149 : fastSearch 0 11 [6, 4, 2, 1, 0, 3, 7, 5] = out1149 :=
  of_decide_eq_true checkedBatch1145.2.2.2.2

def out1150 : List Schedule := []

def out1151 : List Schedule := []

def out1152 : List Schedule := []

def out1153 : List Schedule := []

def out1154 : List Schedule := []

private theorem checkedBatch1150 :
    (decide (fastSearch 0 10 [2, 0, 6, 4, 1, 7, 3, 5] = out1150) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 4, 1, 7, 6, 3, 5] = out1151) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 1, 7, 6, 4, 3, 5] = out1152) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 1, 7, 6, 4, 3, 5] = out1153) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 7, 6, 4, 1, 3, 5] = out1154) = true) := by decide +kernel

theorem checked1150 : fastSearch 0 10 [2, 0, 6, 4, 1, 7, 3, 5] = out1150 :=
  of_decide_eq_true checkedBatch1150.1

theorem checked1151 : fastSearch 0 10 [0, 2, 4, 1, 7, 6, 3, 5] = out1151 :=
  of_decide_eq_true checkedBatch1150.2.1

theorem checked1152 : fastSearch 0 10 [0, 2, 1, 7, 6, 4, 3, 5] = out1152 :=
  of_decide_eq_true checkedBatch1150.2.2.1

theorem checked1153 : fastSearch 0 10 [2, 0, 1, 7, 6, 4, 3, 5] = out1153 :=
  of_decide_eq_true checkedBatch1150.2.2.2.1

theorem checked1154 : fastSearch 0 10 [2, 0, 7, 6, 4, 1, 3, 5] = out1154 :=
  of_decide_eq_true checkedBatch1150.2.2.2.2

def out1155 : List Schedule := []

def out1156 : List Schedule := []

def out1157 : List Schedule := []

def out1158 : List Schedule := []

def out1159 : List Schedule := []

private theorem checkedBatch1155 :
    (decide (fastSearch 0 10 [0, 2, 4, 1, 6, 7, 5, 3] = out1155) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 1, 6, 4, 7, 5, 3] = out1156) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 1, 4, 7, 6, 5, 3] = out1157) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 4, 1, 7, 6, 5, 3] = out1158) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 7, 6, 4, 1, 5, 3] = out1159) = true) := by decide +kernel

theorem checked1155 : fastSearch 0 10 [0, 2, 4, 1, 6, 7, 5, 3] = out1155 :=
  of_decide_eq_true checkedBatch1155.1

theorem checked1156 : fastSearch 0 10 [0, 2, 1, 6, 4, 7, 5, 3] = out1156 :=
  of_decide_eq_true checkedBatch1155.2.1

theorem checked1157 : fastSearch 0 10 [0, 2, 1, 4, 7, 6, 5, 3] = out1157 :=
  of_decide_eq_true checkedBatch1155.2.2.1

theorem checked1158 : fastSearch 0 10 [2, 0, 4, 1, 7, 6, 5, 3] = out1158 :=
  of_decide_eq_true checkedBatch1155.2.2.2.1

theorem checked1159 : fastSearch 0 10 [2, 0, 7, 6, 4, 1, 5, 3] = out1159 :=
  of_decide_eq_true checkedBatch1155.2.2.2.2

end MarkedDeterminantCoverage0
