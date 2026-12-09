/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction52
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction52.next1040
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1041 : List Schedule := [[[[2], [0, 1, 5], [4], [7], [3], [6]], [[2], [5], [1], [0, 4, 7], [3], [6]], [[2, 5], [1, 7], [4], [0], [3], [6]], [[5], [2], [7], [1, 4], [0, 3, 6]], [[5], [2, 7], [4], [1, 6], [3], [0]], [[5], [7], [2, 4, 6], [1], [3], [0]], [[5, 7], [6], [4], [2], [1, 3], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]], [[[2], [0, 1, 5], [4], [7], [3], [6]], [[2], [5], [1], [0, 4, 7], [3], [6]], [[2, 5], [1, 7], [4], [0], [3], [6]], [[5], [2], [7], [1, 4], [0, 3, 6]], [[5], [2, 7], [4], [1, 6], [3], [0]], [[5, 7], [2], [4], [6], [1, 3], [0]], [[7], [5], [2, 4, 6], [3], [1], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]], [[[2], [0, 1, 5], [4], [7], [3], [6]], [[2], [5], [1], [0, 4, 7], [3], [6]], [[2, 5], [1, 7], [4], [0], [3], [6]], [[5], [2], [7], [1, 4], [0, 3, 6]], [[5], [2, 7], [4], [1, 6], [3], [0]], [[5, 7], [2, 4, 6], [1, 3], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]]]

def out1042 : List Schedule := [[[[5], [2], [0], [1, 4, 7], [3], [6]], [[5], [2], [0, 7], [4], [1], [3, 6]], [[5], [2, 7], [0], [4], [1, 6], [3]], [[5], [7], [2], [0, 4, 6], [1], [3]], [[5, 7], [2, 6], [4], [0], [1], [3]], [[7], [5], [6], [2, 4], [0, 1, 3]], [[7], [5, 6], [4], [2, 3], [1], [0]]], [[[5], [2], [0, 1, 4, 7], [3, 6]], [[5], [2, 7], [4], [1], [0, 6], [3]], [[5], [7], [2], [4], [1, 6], [0, 3]], [[5], [7], [2, 4, 6], [1], [3], [0]], [[5, 7], [6], [4], [2], [1, 3], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]], [[[5], [2], [0, 1, 4, 7], [3, 6]], [[5], [2, 7], [4], [1], [0, 6], [3]], [[5], [7], [2], [4], [1, 6], [0, 3]], [[5, 7], [2], [4], [6], [1, 3], [0]], [[7], [5], [2, 4, 6], [3], [1], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]], [[[5], [2], [0, 1, 4, 7], [3, 6]], [[5], [2, 7], [4], [1], [0, 6], [3]], [[5], [7], [2], [4], [1, 6], [0, 3]], [[5, 7], [2, 4, 6], [1, 3], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]]]

def out1043 : List Schedule := [[[[5], [2], [0], [4], [1, 7], [3, 6]], [[5], [2], [0, 4, 7], [1], [6], [3]], [[5], [2, 7], [4], [0], [1, 6], [3]], [[5, 7], [2], [4], [0, 6], [1], [3]], [[7], [5], [2, 4, 6], [0], [1], [3]], [[7], [5], [6], [4], [2], [0, 1, 3]], [[7], [5, 6], [4], [2, 3], [1], [0]]], [[[5], [2], [0], [4], [1, 7], [3, 6]], [[5], [2], [0, 4, 7], [1], [6], [3]], [[5], [2, 7], [4], [0], [1, 6], [3]], [[5, 7], [2], [4], [0, 6], [1], [3]], [[7], [5], [2], [4], [6], [0, 1, 3]], [[7], [5], [2, 4, 6], [3], [1], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]], [[[5], [2], [0], [4], [1, 7], [3, 6]], [[5], [2], [0, 4, 7], [1], [6], [3]], [[5], [2, 7], [4], [0], [1, 6], [3]], [[5, 7], [2], [4], [0, 6], [1], [3]], [[7], [5], [2, 4, 6], [0, 1, 3]], [[7], [5, 6], [4], [2, 3], [1], [0]]], [[[5], [2], [0], [4], [1, 7], [3, 6]], [[5], [2], [0, 4, 7], [1], [6], [3]], [[5], [2], [7], [4], [0, 1, 6], [3]], [[5], [2, 7], [4], [6], [1], [0, 3]], [[5], [7], [2, 4, 6], [1], [3], [0]], [[5, 7], [6], [4], [2], [1, 3], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]], [[[5], [2], [0], [4], [1, 7], [3, 6]], [[5], [2], [0, 4, 7], [1], [6], [3]], [[5], [2], [7], [4], [0, 1, 6], [3]], [[5], [2, 7], [4], [6], [1], [0, 3]], [[5, 7], [2], [4], [6], [1, 3], [0]], [[7], [5], [2, 4, 6], [3], [1], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]], [[[5], [2], [0], [4], [1, 7], [3, 6]], [[5], [2], [0, 4, 7], [1], [6], [3]], [[5], [2], [7], [4], [0, 1, 6], [3]], [[5], [2, 7], [4], [6], [1], [0, 3]], [[5, 7], [2, 4, 6], [1, 3], [0]], [[7], [5, 6], [4], [2, 3], [1], [0]]]]

def out1044 : List Schedule := []

private theorem checkedBatch1040 :
    (decide (fastNext 4 [2, 0, 5, 1, 4, 3, 7, 6] = [[[2], [0, 5], [1], [4], [3, 7], [6]]]) = true) ∧
    (decide (fastSearch 4 12 [2, 0, 1, 5, 4, 7, 3, 6] = out1041) = true) ∧
    (decide (fastSearch 4 11 [5, 2, 0, 1, 4, 7, 3, 6] = out1042) = true) ∧
    (decide (fastSearch 4 11 [5, 2, 0, 4, 1, 7, 3, 6] = out1043) = true) ∧
    (decide (fastSearch 4 11 [5, 2, 0, 1, 7, 4, 3, 6] = out1044) = true) := by decide +kernel

theorem next1040 : fastNext 4 [2, 0, 5, 1, 4, 3, 7, 6] = [[[2], [0, 5], [1], [4], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch1040.1

theorem checked1041 : fastSearch 4 12 [2, 0, 1, 5, 4, 7, 3, 6] = out1041 :=
  of_decide_eq_true checkedBatch1040.2.1

theorem checked1042 : fastSearch 4 11 [5, 2, 0, 1, 4, 7, 3, 6] = out1042 :=
  of_decide_eq_true checkedBatch1040.2.2.1

theorem checked1043 : fastSearch 4 11 [5, 2, 0, 4, 1, 7, 3, 6] = out1043 :=
  of_decide_eq_true checkedBatch1040.2.2.2.1

theorem checked1044 : fastSearch 4 11 [5, 2, 0, 1, 7, 4, 3, 6] = out1044 :=
  of_decide_eq_true checkedBatch1040.2.2.2.2

def out1045 : List Schedule := []

def out1046 : List Schedule := [[[[0, 7], [5], [2], [4], [1], [3, 6]], [[7], [0, 5], [2], [4], [1, 6], [3]], [[7], [5], [0, 2, 4, 6], [1, 3]], [[7], [5, 6], [4], [2], [0, 3], [1]], [[7], [6], [5], [4], [2, 3], [0, 1]]]]

def out1047 : List Schedule := []

def out1048 : List Schedule := []

def out1049 : List Schedule := []

private theorem checkedBatch1045 :
    (decide (fastSearch 4 10 [2, 0, 7, 5, 4, 1, 3, 6] = out1045) = true) ∧
    (decide (fastSearch 4 10 [0, 7, 5, 2, 4, 1, 3, 6] = out1046) = true) ∧
    (decide (fastSearch 4 10 [2, 0, 5, 7, 4, 3, 1, 6] = out1047) = true) ∧
    (decide (fastSearch 4 10 [0, 5, 2, 7, 4, 3, 1, 6] = out1048) = true) ∧
    (decide (fastSearch 4 10 [0, 2, 7, 5, 4, 3, 1, 6] = out1049) = true) := by decide +kernel

theorem checked1045 : fastSearch 4 10 [2, 0, 7, 5, 4, 1, 3, 6] = out1045 :=
  of_decide_eq_true checkedBatch1045.1

theorem checked1046 : fastSearch 4 10 [0, 7, 5, 2, 4, 1, 3, 6] = out1046 :=
  of_decide_eq_true checkedBatch1045.2.1

theorem checked1047 : fastSearch 4 10 [2, 0, 5, 7, 4, 3, 1, 6] = out1047 :=
  of_decide_eq_true checkedBatch1045.2.2.1

theorem checked1048 : fastSearch 4 10 [0, 5, 2, 7, 4, 3, 1, 6] = out1048 :=
  of_decide_eq_true checkedBatch1045.2.2.2.1

theorem checked1049 : fastSearch 4 10 [0, 2, 7, 5, 4, 3, 1, 6] = out1049 :=
  of_decide_eq_true checkedBatch1045.2.2.2.2

def out1050 : List Schedule := []

def out1051 : List Schedule := []

def out1052 : List Schedule := []

def out1053 : List Schedule := []

def out1054 : List Schedule := []

private theorem checkedBatch1050 :
    (decide (fastSearch 4 10 [0, 2, 7, 5, 4, 1, 6, 3] = out1050) = true) ∧
    (decide (fastSearch 4 10 [0, 2, 5, 7, 4, 6, 3, 1] = out1051) = true) ∧
    (decide (fastSearch 4 10 [5, 2, 0, 7, 4, 6, 3, 1] = out1052) = true) ∧
    (decide (fastSearch 4 10 [2, 0, 7, 5, 4, 6, 3, 1] = out1053) = true) ∧
    (decide (fastSearch 4 10 [0, 7, 5, 2, 4, 6, 3, 1] = out1054) = true) := by decide +kernel

theorem checked1050 : fastSearch 4 10 [0, 2, 7, 5, 4, 1, 6, 3] = out1050 :=
  of_decide_eq_true checkedBatch1050.1

theorem checked1051 : fastSearch 4 10 [0, 2, 5, 7, 4, 6, 3, 1] = out1051 :=
  of_decide_eq_true checkedBatch1050.2.1

theorem checked1052 : fastSearch 4 10 [5, 2, 0, 7, 4, 6, 3, 1] = out1052 :=
  of_decide_eq_true checkedBatch1050.2.2.1

theorem checked1053 : fastSearch 4 10 [2, 0, 7, 5, 4, 6, 3, 1] = out1053 :=
  of_decide_eq_true checkedBatch1050.2.2.2.1

theorem checked1054 : fastSearch 4 10 [0, 7, 5, 2, 4, 6, 3, 1] = out1054 :=
  of_decide_eq_true checkedBatch1050.2.2.2.2

def out1055 : List Schedule := []

def out1057 : List Schedule := [[[[5], [2], [0, 7], [4], [1], [3, 6]], [[5], [2, 7], [0], [4], [1, 6], [3]], [[5], [7], [2], [0, 4, 6], [1], [3]], [[5, 7], [2, 6], [4], [0], [1], [3]], [[7], [5], [6], [2, 4], [0, 1, 3]], [[7], [5, 6], [4], [2, 3], [1], [0]]]]

def out1058 : List Schedule := []

def out1059 : List Schedule := []

private theorem checkedBatch1055 :
    (decide (fastSearch 4 10 [7, 5, 2, 0, 4, 6, 3, 1] = out1055) = true) ∧
    (decide (fastNext 4 [0, 2, 5, 7, 4, 1, 3, 6] = [[[0, 2, 5], [7], [4], [1], [3], [6]],
      [[0, 2], [5, 7], [4], [1], [3], [6]],
      [[0], [2, 5, 7], [4], [1], [3], [6]],
      [[0, 2], [5], [7], [4], [1, 3], [6]],
      [[0], [2, 5], [7], [4], [1, 3], [6]],
      [[0], [2], [5, 7], [4], [1, 3], [6]],
      [[0, 2], [5], [7], [4], [1], [3, 6]],
      [[0], [2, 5], [7], [4], [1], [3, 6]],
      [[0], [2], [5, 7], [4], [1], [3, 6]],
      [[0], [2], [5], [7], [4], [1, 3, 6]],
      [[0, 2, 5], [7], [4], [1, 3, 6]],
      [[0, 2], [5, 7], [4], [1, 3, 6]],
      [[0], [2, 5, 7], [4], [1, 3, 6]],
      [[0, 2, 5, 7], [4], [1, 3, 6]]]) = true) ∧
    (decide (fastSearch 4 11 [5, 2, 0, 7, 4, 1, 3, 6] = out1057) = true) ∧
    (decide (fastSearch 4 11 [2, 0, 5, 1, 4, 7, 6, 3] = out1058) = true) ∧
    (decide (fastSearch 4 11 [2, 0, 5, 7, 4, 1, 6, 3] = out1059) = true) := by decide +kernel

theorem checked1055 : fastSearch 4 10 [7, 5, 2, 0, 4, 6, 3, 1] = out1055 :=
  of_decide_eq_true checkedBatch1055.1

theorem next1056 : fastNext 4 [0, 2, 5, 7, 4, 1, 3, 6] = [[[0, 2, 5], [7], [4], [1], [3], [6]], [[0, 2], [5, 7], [4], [1], [3], [6]], [[0], [2, 5, 7], [4], [1], [3], [6]], [[0, 2], [5], [7], [4], [1, 3], [6]], [[0], [2, 5], [7], [4], [1, 3], [6]], [[0], [2], [5, 7], [4], [1, 3], [6]], [[0, 2], [5], [7], [4], [1], [3, 6]], [[0], [2, 5], [7], [4], [1], [3, 6]], [[0], [2], [5, 7], [4], [1], [3, 6]], [[0], [2], [5], [7], [4], [1, 3, 6]], [[0, 2, 5], [7], [4], [1, 3, 6]], [[0, 2], [5, 7], [4], [1, 3, 6]], [[0], [2, 5, 7], [4], [1, 3, 6]], [[0, 2, 5, 7], [4], [1, 3, 6]]] :=
  of_decide_eq_true checkedBatch1055.2.1

theorem checked1057 : fastSearch 4 11 [5, 2, 0, 7, 4, 1, 3, 6] = out1057 :=
  of_decide_eq_true checkedBatch1055.2.2.1

theorem checked1058 : fastSearch 4 11 [2, 0, 5, 1, 4, 7, 6, 3] = out1058 :=
  of_decide_eq_true checkedBatch1055.2.2.2.1

theorem checked1059 : fastSearch 4 11 [2, 0, 5, 7, 4, 1, 6, 3] = out1059 :=
  of_decide_eq_true checkedBatch1055.2.2.2.2

end MarkedDeterminantCoverage4
