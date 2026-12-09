/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction55
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction55.checked1100
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1100 : List Schedule := []

def out1101 : List Schedule := []

def out1102 : List Schedule := []

def out1103 : List Schedule := []

def out1104 : List Schedule := []

private theorem checkedBatch1100 :
    (decide (fastSearch 7 10 [0, 5, 3, 1, 4, 6, 2, 7] = out1100) = true) ∧
    (decide (fastSearch 7 10 [0, 3, 5, 4, 1, 6, 2, 7] = out1101) = true) ∧
    (decide (fastSearch 7 10 [5, 3, 0, 4, 1, 6, 2, 7] = out1102) = true) ∧
    (decide (fastSearch 7 10 [5, 3, 0, 1, 4, 2, 7, 6] = out1103) = true) ∧
    (decide (fastSearch 7 10 [5, 3, 0, 1, 4, 7, 6, 2] = out1104) = true) := by decide +kernel

theorem checked1100 : fastSearch 7 10 [0, 5, 3, 1, 4, 6, 2, 7] = out1100 :=
  of_decide_eq_true checkedBatch1100.1

theorem checked1101 : fastSearch 7 10 [0, 3, 5, 4, 1, 6, 2, 7] = out1101 :=
  of_decide_eq_true checkedBatch1100.2.1

theorem checked1102 : fastSearch 7 10 [5, 3, 0, 4, 1, 6, 2, 7] = out1102 :=
  of_decide_eq_true checkedBatch1100.2.2.1

theorem checked1103 : fastSearch 7 10 [5, 3, 0, 1, 4, 2, 7, 6] = out1103 :=
  of_decide_eq_true checkedBatch1100.2.2.2.1

theorem checked1104 : fastSearch 7 10 [5, 3, 0, 1, 4, 7, 6, 2] = out1104 :=
  of_decide_eq_true checkedBatch1100.2.2.2.2

def out1105 : List Schedule := []

def out1106 : List Schedule := []

def out1107 : List Schedule := []

def out1109 : List Schedule := []

private theorem checkedBatch1105 :
    (decide (fastSearch 7 10 [3, 0, 5, 4, 1, 7, 6, 2] = out1105) = true) ∧
    (decide (fastSearch 7 10 [0, 5, 3, 4, 1, 7, 6, 2] = out1106) = true) ∧
    (decide (fastSearch 7 10 [5, 3, 0, 4, 1, 7, 6, 2] = out1107) = true) ∧
    (decide (fastNext 7 [0, 3, 5, 1, 4, 2, 6, 7] = [[[0, 3, 5], [1], [4], [2], [6], [7]],
      [[0, 3], [5], [1, 4], [2], [6], [7]],
      [[0], [3, 5], [1, 4], [2], [6], [7]],
      [[0, 3], [5], [1], [4], [2, 6], [7]],
      [[0], [3, 5], [1], [4], [2, 6], [7]],
      [[0], [3], [5], [1, 4], [2, 6], [7]],
      [[0, 3, 5], [1, 4], [2, 6], [7]],
      [[0, 3, 5], [1], [4], [2], [6, 7]],
      [[0, 3, 5], [1], [4], [2, 6, 7]],
      [[0, 3], [5], [1, 4], [2, 6, 7]],
      [[0], [3, 5], [1, 4], [2, 6, 7]],
      [[0, 3, 5], [1, 4], [2, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [3, 5, 1, 0, 2, 6, 4, 7] = out1109) = true) := by decide +kernel

theorem checked1105 : fastSearch 7 10 [3, 0, 5, 4, 1, 7, 6, 2] = out1105 :=
  of_decide_eq_true checkedBatch1105.1

theorem checked1106 : fastSearch 7 10 [0, 5, 3, 4, 1, 7, 6, 2] = out1106 :=
  of_decide_eq_true checkedBatch1105.2.1

theorem checked1107 : fastSearch 7 10 [5, 3, 0, 4, 1, 7, 6, 2] = out1107 :=
  of_decide_eq_true checkedBatch1105.2.2.1

theorem next1108 : fastNext 7 [0, 3, 5, 1, 4, 2, 6, 7] = [[[0, 3, 5], [1], [4], [2], [6], [7]], [[0, 3], [5], [1, 4], [2], [6], [7]], [[0], [3, 5], [1, 4], [2], [6], [7]], [[0, 3], [5], [1], [4], [2, 6], [7]], [[0], [3, 5], [1], [4], [2, 6], [7]], [[0], [3], [5], [1, 4], [2, 6], [7]], [[0, 3, 5], [1, 4], [2, 6], [7]], [[0, 3, 5], [1], [4], [2], [6, 7]], [[0, 3, 5], [1], [4], [2, 6, 7]], [[0, 3], [5], [1, 4], [2, 6, 7]], [[0], [3, 5], [1, 4], [2, 6, 7]], [[0, 3, 5], [1, 4], [2, 6, 7]]] :=
  of_decide_eq_true checkedBatch1105.2.2.2.1

theorem checked1109 : fastSearch 7 10 [3, 5, 1, 0, 2, 6, 4, 7] = out1109 :=
  of_decide_eq_true checkedBatch1105.2.2.2.2

def out1110 : List Schedule := []

def out1111 : List Schedule := []

def out1112 : List Schedule := []

def out1113 : List Schedule := []

def out1114 : List Schedule := []

private theorem checkedBatch1110 :
    (decide (fastSearch 7 8 [5, 3, 6, 0, 1, 2, 4, 7] = out1110) = true) ∧
    (decide (fastSearch 7 8 [5, 3, 0, 6, 2, 1, 4, 7] = out1111) = true) ∧
    (decide (fastSearch 7 8 [3, 5, 6, 0, 2, 1, 4, 7] = out1112) = true) ∧
    (decide (fastSearch 7 8 [5, 3, 0, 6, 1, 4, 2, 7] = out1113) = true) ∧
    (decide (fastSearch 7 8 [3, 5, 6, 0, 1, 4, 2, 7] = out1114) = true) := by decide +kernel

theorem checked1110 : fastSearch 7 8 [5, 3, 6, 0, 1, 2, 4, 7] = out1110 :=
  of_decide_eq_true checkedBatch1110.1

theorem checked1111 : fastSearch 7 8 [5, 3, 0, 6, 2, 1, 4, 7] = out1111 :=
  of_decide_eq_true checkedBatch1110.2.1

theorem checked1112 : fastSearch 7 8 [3, 5, 6, 0, 2, 1, 4, 7] = out1112 :=
  of_decide_eq_true checkedBatch1110.2.2.1

theorem checked1113 : fastSearch 7 8 [5, 3, 0, 6, 1, 4, 2, 7] = out1113 :=
  of_decide_eq_true checkedBatch1110.2.2.2.1

theorem checked1114 : fastSearch 7 8 [3, 5, 6, 0, 1, 4, 2, 7] = out1114 :=
  of_decide_eq_true checkedBatch1110.2.2.2.2

def out1115 : List Schedule := []

def out1116 : List Schedule := []

def out1117 : List Schedule := []

def out1118 : List Schedule := []

def out1119 : List Schedule := []

private theorem checkedBatch1115 :
    (decide (fastSearch 7 8 [3, 5, 0, 6, 4, 2, 1, 7] = out1115) = true) ∧
    (decide (fastSearch 7 8 [5, 3, 6, 0, 4, 2, 1, 7] = out1116) = true) ∧
    (decide (fastSearch 7 8 [5, 3, 6, 0, 2, 1, 7, 4] = out1117) = true) ∧
    (decide (fastSearch 7 8 [5, 3, 6, 0, 1, 7, 4, 2] = out1118) = true) ∧
    (decide (fastSearch 7 8 [5, 3, 0, 6, 7, 4, 2, 1] = out1119) = true) := by decide +kernel

theorem checked1115 : fastSearch 7 8 [3, 5, 0, 6, 4, 2, 1, 7] = out1115 :=
  of_decide_eq_true checkedBatch1115.1

theorem checked1116 : fastSearch 7 8 [5, 3, 6, 0, 4, 2, 1, 7] = out1116 :=
  of_decide_eq_true checkedBatch1115.2.1

theorem checked1117 : fastSearch 7 8 [5, 3, 6, 0, 2, 1, 7, 4] = out1117 :=
  of_decide_eq_true checkedBatch1115.2.2.1

theorem checked1118 : fastSearch 7 8 [5, 3, 6, 0, 1, 7, 4, 2] = out1118 :=
  of_decide_eq_true checkedBatch1115.2.2.2.1

theorem checked1119 : fastSearch 7 8 [5, 3, 0, 6, 7, 4, 2, 1] = out1119 :=
  of_decide_eq_true checkedBatch1115.2.2.2.2

end MarkedDeterminantCoverage7
