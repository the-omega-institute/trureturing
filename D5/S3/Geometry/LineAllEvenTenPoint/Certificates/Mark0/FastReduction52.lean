/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction52
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction52.checked1040
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1040 : List Schedule := []

def out1041 : List Schedule := []

def out1042 : List Schedule := []

def out1044 : List Schedule := []

private theorem checkedBatch1040 :
    (decide (fastSearch 0 11 [2, 0, 1, 4, 6, 7, 5, 3] = out1040) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 6, 4, 1, 7, 5, 3] = out1041) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 6, 4, 1, 7, 5, 3] = out1042) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 4, 6, 3, 5, 7] = [[[0], [2], [1, 4, 6], [3], [5], [7]],
      [[0, 2], [1, 4, 6], [3], [5], [7]],
      [[0], [2], [1, 4], [6], [3, 5], [7]],
      [[0], [2], [1], [4, 6], [3, 5], [7]],
      [[0], [2], [1, 4], [6], [3], [5, 7]],
      [[0], [2], [1], [4, 6], [3], [5, 7]],
      [[0], [2], [1], [4], [6], [3, 5, 7]],
      [[0, 2], [1], [4], [6], [3, 5, 7]],
      [[0], [2], [1, 4, 6], [3, 5, 7]],
      [[0, 2], [1, 4, 6], [3, 5, 7]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 6, 1, 3, 2, 5, 7] = out1044) = true) := by decide +kernel

theorem checked1040 : fastSearch 0 11 [2, 0, 1, 4, 6, 7, 5, 3] = out1040 :=
  of_decide_eq_true checkedBatch1040.1

theorem checked1041 : fastSearch 0 11 [0, 2, 6, 4, 1, 7, 5, 3] = out1041 :=
  of_decide_eq_true checkedBatch1040.2.1

theorem checked1042 : fastSearch 0 11 [2, 0, 6, 4, 1, 7, 5, 3] = out1042 :=
  of_decide_eq_true checkedBatch1040.2.2.1

theorem next1043 : fastNext 0 [0, 2, 1, 4, 6, 3, 5, 7] = [[[0], [2], [1, 4, 6], [3], [5], [7]], [[0, 2], [1, 4, 6], [3], [5], [7]], [[0], [2], [1, 4], [6], [3, 5], [7]], [[0], [2], [1], [4, 6], [3, 5], [7]], [[0], [2], [1, 4], [6], [3], [5, 7]], [[0], [2], [1], [4, 6], [3], [5, 7]], [[0], [2], [1], [4], [6], [3, 5, 7]], [[0, 2], [1], [4], [6], [3, 5, 7]], [[0], [2], [1, 4, 6], [3, 5, 7]], [[0, 2], [1, 4, 6], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch1040.2.2.2.1

theorem checked1044 : fastSearch 0 10 [0, 4, 6, 1, 3, 2, 5, 7] = out1044 :=
  of_decide_eq_true checkedBatch1040.2.2.2.2

def out1045 : List Schedule := []

def out1046 : List Schedule := []

def out1047 : List Schedule := []

def out1048 : List Schedule := []

def out1049 : List Schedule := []

private theorem checkedBatch1045 :
    (decide (fastSearch 0 9 [0, 6, 4, 2, 1, 5, 3, 7] = out1045) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 4, 1, 5, 2, 3, 7] = out1046) = true) ∧
    (decide (fastSearch 0 9 [6, 4, 0, 5, 2, 1, 3, 7] = out1047) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 4, 1, 2, 5, 7, 3] = out1048) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 6, 2, 1, 5, 7, 3] = out1049) = true) := by decide +kernel

theorem checked1045 : fastSearch 0 9 [0, 6, 4, 2, 1, 5, 3, 7] = out1045 :=
  of_decide_eq_true checkedBatch1045.1

theorem checked1046 : fastSearch 0 9 [0, 6, 4, 1, 5, 2, 3, 7] = out1046 :=
  of_decide_eq_true checkedBatch1045.2.1

theorem checked1047 : fastSearch 0 9 [6, 4, 0, 5, 2, 1, 3, 7] = out1047 :=
  of_decide_eq_true checkedBatch1045.2.2.1

theorem checked1048 : fastSearch 0 9 [0, 6, 4, 1, 2, 5, 7, 3] = out1048 :=
  of_decide_eq_true checkedBatch1045.2.2.2.1

theorem checked1049 : fastSearch 0 9 [0, 4, 6, 2, 1, 5, 7, 3] = out1049 :=
  of_decide_eq_true checkedBatch1045.2.2.2.2

def out1050 : List Schedule := []

def out1051 : List Schedule := []

def out1052 : List Schedule := []

def out1053 : List Schedule := []

def out1054 : List Schedule := []

private theorem checkedBatch1050 :
    (decide (fastSearch 0 9 [6, 4, 0, 2, 1, 5, 7, 3] = out1050) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 6, 1, 5, 2, 7, 3] = out1051) = true) ∧
    (decide (fastSearch 0 9 [6, 4, 0, 1, 5, 2, 7, 3] = out1052) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 4, 5, 2, 1, 7, 3] = out1053) = true) ∧
    (decide (fastSearch 0 9 [6, 4, 0, 5, 2, 1, 7, 3] = out1054) = true) := by decide +kernel

theorem checked1050 : fastSearch 0 9 [6, 4, 0, 2, 1, 5, 7, 3] = out1050 :=
  of_decide_eq_true checkedBatch1050.1

theorem checked1051 : fastSearch 0 9 [0, 4, 6, 1, 5, 2, 7, 3] = out1051 :=
  of_decide_eq_true checkedBatch1050.2.1

theorem checked1052 : fastSearch 0 9 [6, 4, 0, 1, 5, 2, 7, 3] = out1052 :=
  of_decide_eq_true checkedBatch1050.2.2.1

theorem checked1053 : fastSearch 0 9 [0, 6, 4, 5, 2, 1, 7, 3] = out1053 :=
  of_decide_eq_true checkedBatch1050.2.2.2.1

theorem checked1054 : fastSearch 0 9 [6, 4, 0, 5, 2, 1, 7, 3] = out1054 :=
  of_decide_eq_true checkedBatch1050.2.2.2.2

def out1056 : List Schedule := []

def out1057 : List Schedule := []

def out1058 : List Schedule := []

def out1059 : List Schedule := []

private theorem checkedBatch1055 :
    (decide (fastNext 0 [0, 4, 6, 1, 2, 5, 3, 7] = [[[0], [4, 6], [1, 2], [5], [3], [7]],
      [[0], [4, 6], [1], [2, 5], [3], [7]],
      [[0], [4], [6], [1, 2, 5], [3], [7]],
      [[0, 4], [6], [1, 2, 5], [3], [7]],
      [[0, 4, 6], [1, 2, 5], [3], [7]],
      [[0], [4, 6], [1], [2], [5], [3, 7]],
      [[0], [4], [6], [1, 2], [5], [3, 7]],
      [[0, 4, 6], [1, 2], [5], [3, 7]],
      [[0], [4], [6], [1], [2, 5], [3, 7]],
      [[0, 4, 6], [1], [2, 5], [3, 7]],
      [[0], [4, 6], [1, 2, 5], [3, 7]],
      [[0, 4, 6], [1, 2, 5], [3, 7]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 1, 6, 5, 3, 2, 7] = out1056) = true) ∧
    (decide (fastSearch 0 10 [4, 0, 1, 6, 5, 3, 2, 7] = out1057) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 4, 2, 1, 3, 7, 5] = out1058) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 4, 1, 3, 2, 7, 5] = out1059) = true) := by decide +kernel

theorem next1055 : fastNext 0 [0, 4, 6, 1, 2, 5, 3, 7] = [[[0], [4, 6], [1, 2], [5], [3], [7]], [[0], [4, 6], [1], [2, 5], [3], [7]], [[0], [4], [6], [1, 2, 5], [3], [7]], [[0, 4], [6], [1, 2, 5], [3], [7]], [[0, 4, 6], [1, 2, 5], [3], [7]], [[0], [4, 6], [1], [2], [5], [3, 7]], [[0], [4], [6], [1, 2], [5], [3, 7]], [[0, 4, 6], [1, 2], [5], [3, 7]], [[0], [4], [6], [1], [2, 5], [3, 7]], [[0, 4, 6], [1], [2, 5], [3, 7]], [[0], [4, 6], [1, 2, 5], [3, 7]], [[0, 4, 6], [1, 2, 5], [3, 7]]] :=
  of_decide_eq_true checkedBatch1055.1

theorem checked1056 : fastSearch 0 10 [0, 4, 1, 6, 5, 3, 2, 7] = out1056 :=
  of_decide_eq_true checkedBatch1055.2.1

theorem checked1057 : fastSearch 0 10 [4, 0, 1, 6, 5, 3, 2, 7] = out1057 :=
  of_decide_eq_true checkedBatch1055.2.2.1

theorem checked1058 : fastSearch 0 9 [0, 6, 4, 2, 1, 3, 7, 5] = out1058 :=
  of_decide_eq_true checkedBatch1055.2.2.2.1

theorem checked1059 : fastSearch 0 9 [0, 6, 4, 1, 3, 2, 7, 5] = out1059 :=
  of_decide_eq_true checkedBatch1055.2.2.2.2

end MarkedDeterminantCoverage0
