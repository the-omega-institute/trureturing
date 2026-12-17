/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction55
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction55.checked1100
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1100 : List Schedule := []

def out1101 : List Schedule := []

def out1102 : List Schedule := []

def out1103 : List Schedule := []

def out1104 : List Schedule := []

private theorem checkedBatch1100 :
    (decide (fastSearch 0 8 [6, 4, 0, 7, 1, 3, 2, 5] = out1100) = true) ∧
    (decide (fastSearch 0 8 [0, 6, 4, 1, 7, 2, 5, 3] = out1101) = true) ∧
    (decide (fastSearch 0 8 [0, 4, 6, 7, 1, 2, 5, 3] = out1102) = true) ∧
    (decide (fastSearch 0 8 [6, 4, 0, 7, 1, 2, 5, 3] = out1103) = true) ∧
    (decide (fastSearch 0 8 [0, 4, 6, 1, 7, 5, 3, 2] = out1104) = true) := by decide +kernel

theorem checked1100 : fastSearch 0 8 [6, 4, 0, 7, 1, 3, 2, 5] = out1100 :=
  of_decide_eq_true checkedBatch1100.1

theorem checked1101 : fastSearch 0 8 [0, 6, 4, 1, 7, 2, 5, 3] = out1101 :=
  of_decide_eq_true checkedBatch1100.2.1

theorem checked1102 : fastSearch 0 8 [0, 4, 6, 7, 1, 2, 5, 3] = out1102 :=
  of_decide_eq_true checkedBatch1100.2.2.1

theorem checked1103 : fastSearch 0 8 [6, 4, 0, 7, 1, 2, 5, 3] = out1103 :=
  of_decide_eq_true checkedBatch1100.2.2.2.1

theorem checked1104 : fastSearch 0 8 [0, 4, 6, 1, 7, 5, 3, 2] = out1104 :=
  of_decide_eq_true checkedBatch1100.2.2.2.2

def out1105 : List Schedule := []

def out1106 : List Schedule := []

def out1107 : List Schedule := []

def out1108 : List Schedule := []

private theorem checkedBatch1105 :
    (decide (fastSearch 0 8 [4, 0, 6, 1, 7, 5, 3, 2] = out1105) = true) ∧
    (decide (fastSearch 0 8 [6, 4, 0, 1, 7, 5, 3, 2] = out1106) = true) ∧
    (decide (fastSearch 0 8 [0, 6, 4, 7, 1, 5, 3, 2] = out1107) = true) ∧
    (decide (fastSearch 0 8 [6, 4, 0, 7, 1, 5, 3, 2] = out1108) = true) ∧
    (decide (fastNext 0 [0, 4, 6, 1, 7, 2, 3, 5] = [[[0], [4, 6], [1, 7], [2], [3], [5]],
      [[0], [4, 6], [1], [7], [2, 3], [5]],
      [[0], [4], [6], [1, 7], [2, 3], [5]],
      [[0, 4, 6], [1, 7], [2, 3], [5]],
      [[0], [4, 6], [1], [7], [2], [3, 5]],
      [[0], [4], [6], [1, 7], [2], [3, 5]],
      [[0, 4, 6], [1, 7], [2], [3, 5]],
      [[0], [4], [6], [1], [7], [2, 3, 5]],
      [[0, 4], [6], [1], [7], [2, 3, 5]],
      [[0, 4, 6], [1], [7], [2, 3, 5]],
      [[0], [4, 6], [1, 7], [2, 3, 5]],
      [[0, 4, 6], [1, 7], [2, 3, 5]]]) = true) := by decide +kernel

theorem checked1105 : fastSearch 0 8 [4, 0, 6, 1, 7, 5, 3, 2] = out1105 :=
  of_decide_eq_true checkedBatch1105.1

theorem checked1106 : fastSearch 0 8 [6, 4, 0, 1, 7, 5, 3, 2] = out1106 :=
  of_decide_eq_true checkedBatch1105.2.1

theorem checked1107 : fastSearch 0 8 [0, 6, 4, 7, 1, 5, 3, 2] = out1107 :=
  of_decide_eq_true checkedBatch1105.2.2.1

theorem checked1108 : fastSearch 0 8 [6, 4, 0, 7, 1, 5, 3, 2] = out1108 :=
  of_decide_eq_true checkedBatch1105.2.2.2.1

theorem next1109 : fastNext 0 [0, 4, 6, 1, 7, 2, 3, 5] = [[[0], [4, 6], [1, 7], [2], [3], [5]], [[0], [4, 6], [1], [7], [2, 3], [5]], [[0], [4], [6], [1, 7], [2, 3], [5]], [[0, 4, 6], [1, 7], [2, 3], [5]], [[0], [4, 6], [1], [7], [2], [3, 5]], [[0], [4], [6], [1, 7], [2], [3, 5]], [[0, 4, 6], [1, 7], [2], [3, 5]], [[0], [4], [6], [1], [7], [2, 3, 5]], [[0, 4], [6], [1], [7], [2, 3, 5]], [[0, 4, 6], [1], [7], [2, 3, 5]], [[0], [4, 6], [1, 7], [2, 3, 5]], [[0, 4, 6], [1, 7], [2, 3, 5]]] :=
  of_decide_eq_true checkedBatch1105.2.2.2.2

def out1110 : List Schedule := []

def out1111 : List Schedule := []

def out1112 : List Schedule := []

private theorem checkedBatch1110 :
    (decide (fastSearch 0 9 [0, 4, 6, 1, 2, 7, 5, 3] = out1110) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 1, 6, 7, 2, 5, 3] = out1111) = true) ∧
    (decide (fastSearch 0 9 [4, 0, 6, 1, 7, 2, 5, 3] = out1112) = true) ∧
    (decide (fastNext 0 [0, 4, 1, 6, 2, 7, 3, 5] = [[[0], [4], [1, 6], [2, 7], [3], [5]],
      [[0], [4], [1, 6], [2], [7], [3, 5]],
      [[0], [4], [1], [6], [2, 7], [3, 5]],
      [[0, 4], [1, 6], [2, 7], [3, 5]]]) = true) ∧
    (decide (fastNext 0 [0, 4, 1, 2, 6, 3, 7, 5] = [[[0], [4], [1, 2, 6], [3], [7], [5]],
      [[0, 4], [1, 2, 6], [3], [7], [5]],
      [[0], [4], [1, 2], [6], [3, 7], [5]],
      [[0], [4], [1], [2, 6], [3, 7], [5]]]) = true) := by decide +kernel

theorem checked1110 : fastSearch 0 9 [0, 4, 6, 1, 2, 7, 5, 3] = out1110 :=
  of_decide_eq_true checkedBatch1110.1

theorem checked1111 : fastSearch 0 9 [0, 4, 1, 6, 7, 2, 5, 3] = out1111 :=
  of_decide_eq_true checkedBatch1110.2.1

theorem checked1112 : fastSearch 0 9 [4, 0, 6, 1, 7, 2, 5, 3] = out1112 :=
  of_decide_eq_true checkedBatch1110.2.2.1

theorem next1113 : fastNext 0 [0, 4, 1, 6, 2, 7, 3, 5] = [[[0], [4], [1, 6], [2, 7], [3], [5]], [[0], [4], [1, 6], [2], [7], [3, 5]], [[0], [4], [1], [6], [2, 7], [3, 5]], [[0, 4], [1, 6], [2, 7], [3, 5]]] :=
  of_decide_eq_true checkedBatch1110.2.2.2.1

theorem next1114 : fastNext 0 [0, 4, 1, 2, 6, 3, 7, 5] = [[[0], [4], [1, 2, 6], [3], [7], [5]], [[0, 4], [1, 2, 6], [3], [7], [5]], [[0], [4], [1, 2], [6], [3, 7], [5]], [[0], [4], [1], [2, 6], [3, 7], [5]]] :=
  of_decide_eq_true checkedBatch1110.2.2.2.2

def out1115 : List Schedule := []

def out1116 : List Schedule := []

def out1117 : List Schedule := []

def out1118 : List Schedule := []

def out1119 : List Schedule := []

private theorem checkedBatch1115 :
    (decide (fastSearch 0 10 [0, 6, 4, 1, 2, 3, 7, 5] = out1115) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 6, 4, 3, 2, 7, 5] = out1116) = true) ∧
    (decide (fastSearch 0 10 [6, 4, 1, 0, 3, 2, 7, 5] = out1117) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 6, 4, 2, 7, 3, 5] = out1118) = true) ∧
    (decide (fastSearch 0 10 [6, 4, 1, 0, 2, 7, 3, 5] = out1119) = true) := by decide +kernel

theorem checked1115 : fastSearch 0 10 [0, 6, 4, 1, 2, 3, 7, 5] = out1115 :=
  of_decide_eq_true checkedBatch1115.1

theorem checked1116 : fastSearch 0 10 [0, 1, 6, 4, 3, 2, 7, 5] = out1116 :=
  of_decide_eq_true checkedBatch1115.2.1

theorem checked1117 : fastSearch 0 10 [6, 4, 1, 0, 3, 2, 7, 5] = out1117 :=
  of_decide_eq_true checkedBatch1115.2.2.1

theorem checked1118 : fastSearch 0 10 [0, 1, 6, 4, 2, 7, 3, 5] = out1118 :=
  of_decide_eq_true checkedBatch1115.2.2.2.1

theorem checked1119 : fastSearch 0 10 [6, 4, 1, 0, 2, 7, 3, 5] = out1119 :=
  of_decide_eq_true checkedBatch1115.2.2.2.2

end MarkedDeterminantCoverage0
