/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction52
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction52.checked1040
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1040 : List Schedule := []

def out1041 : List Schedule := []

def out1042 : List Schedule := []

def out1043 : List Schedule := []

def out1044 : List Schedule := []

private theorem checkedBatch1040 :
    (decide (fastSearch 3 10 [1, 5, 0, 3, 7, 6, 4, 2] = out1040) = true) ∧
    (decide (fastSearch 3 10 [1, 5, 3, 0, 7, 6, 4, 2] = out1041) = true) ∧
    (decide (fastSearch 3 10 [1, 5, 0, 7, 3, 6, 4, 2] = out1042) = true) ∧
    (decide (fastSearch 3 10 [1, 5, 7, 3, 0, 6, 4, 2] = out1043) = true) ∧
    (decide (fastSearch 3 10 [5, 1, 7, 3, 0, 6, 4, 2] = out1044) = true) := by decide +kernel

theorem checked1040 : fastSearch 3 10 [1, 5, 0, 3, 7, 6, 4, 2] = out1040 :=
  of_decide_eq_true checkedBatch1040.1

theorem checked1041 : fastSearch 3 10 [1, 5, 3, 0, 7, 6, 4, 2] = out1041 :=
  of_decide_eq_true checkedBatch1040.2.1

theorem checked1042 : fastSearch 3 10 [1, 5, 0, 7, 3, 6, 4, 2] = out1042 :=
  of_decide_eq_true checkedBatch1040.2.2.1

theorem checked1043 : fastSearch 3 10 [1, 5, 7, 3, 0, 6, 4, 2] = out1043 :=
  of_decide_eq_true checkedBatch1040.2.2.2.1

theorem checked1044 : fastSearch 3 10 [5, 1, 7, 3, 0, 6, 4, 2] = out1044 :=
  of_decide_eq_true checkedBatch1040.2.2.2.2

def out1046 : List Schedule := []

def out1047 : List Schedule := []

def out1049 : List Schedule := []

private theorem checkedBatch1045 :
    (decide (fastNext 3 [1, 5, 0, 3, 7, 2, 4, 6] = [[[1], [5], [0, 3, 7], [2], [4], [6]],
      [[1, 5], [0], [3], [7], [2, 4], [6]],
      [[1, 5], [0, 3, 7], [2, 4], [6]],
      [[1, 5], [0], [3], [7], [2], [4, 6]],
      [[1, 5], [0, 3, 7], [2], [4, 6]],
      [[1], [5], [0], [3], [7], [2, 4, 6]],
      [[1], [5], [0, 3], [7], [2, 4, 6]],
      [[1], [5], [0], [3, 7], [2, 4, 6]],
      [[1], [5], [0, 3, 7], [2, 4, 6]],
      [[1, 5], [0, 3, 7], [2, 4, 6]]]) = true) ∧
    (decide (fastSearch 3 11 [1, 5, 0, 3, 2, 7, 6, 4] = out1046) = true) ∧
    (decide (fastSearch 3 11 [1, 0, 5, 3, 7, 2, 6, 4] = out1047) = true) ∧
    (decide (fastNext 3 [1, 0, 5, 3, 2, 7, 4, 6] = [[[1], [0, 5], [3], [2, 7], [4], [6]],
      [[1], [0, 5], [3], [2], [7], [4, 6]],
      [[1], [0], [5], [3], [2, 7], [4, 6]]]) = true) ∧
    (decide (fastSearch 3 12 [0, 5, 3, 2, 1, 7, 4, 6] = out1049) = true) := by decide +kernel

theorem next1045 : fastNext 3 [1, 5, 0, 3, 7, 2, 4, 6] = [[[1], [5], [0, 3, 7], [2], [4], [6]], [[1, 5], [0], [3], [7], [2, 4], [6]], [[1, 5], [0, 3, 7], [2, 4], [6]], [[1, 5], [0], [3], [7], [2], [4, 6]], [[1, 5], [0, 3, 7], [2], [4, 6]], [[1], [5], [0], [3], [7], [2, 4, 6]], [[1], [5], [0, 3], [7], [2, 4, 6]], [[1], [5], [0], [3, 7], [2, 4, 6]], [[1], [5], [0, 3, 7], [2, 4, 6]], [[1, 5], [0, 3, 7], [2, 4, 6]]] :=
  of_decide_eq_true checkedBatch1045.1

theorem checked1046 : fastSearch 3 11 [1, 5, 0, 3, 2, 7, 6, 4] = out1046 :=
  of_decide_eq_true checkedBatch1045.2.1

theorem checked1047 : fastSearch 3 11 [1, 0, 5, 3, 7, 2, 6, 4] = out1047 :=
  of_decide_eq_true checkedBatch1045.2.2.1

theorem next1048 : fastNext 3 [1, 0, 5, 3, 2, 7, 4, 6] = [[[1], [0, 5], [3], [2, 7], [4], [6]], [[1], [0, 5], [3], [2], [7], [4, 6]], [[1], [0], [5], [3], [2, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch1045.2.2.2.1

theorem checked1049 : fastSearch 3 12 [0, 5, 3, 2, 1, 7, 4, 6] = out1049 :=
  of_decide_eq_true checkedBatch1045.2.2.2.2

def out1050 : List Schedule := []

def out1052 : List Schedule := []

def out1053 : List Schedule := []

def out1054 : List Schedule := []

private theorem checkedBatch1050 :
    (decide (fastSearch 3 12 [5, 3, 2, 1, 0, 7, 4, 6] = out1050) = true) ∧
    (decide (fastNext 3 [0, 1, 2, 3, 5, 4, 7, 6] = [[[0, 1, 2], [3], [5], [4], [7], [6]],
      [[0, 1, 2], [3, 5], [4], [7], [6]],
      [[0], [1], [2, 3, 5], [4], [7], [6]],
      [[0, 1, 2, 3, 5], [4], [7], [6]],
      [[0, 1], [2], [3], [5], [4, 7], [6]],
      [[0], [1, 2], [3], [5], [4, 7], [6]],
      [[0, 1, 2, 3], [5], [4, 7], [6]],
      [[0, 1], [2, 3, 5], [4, 7], [6]],
      [[0], [1, 2, 3, 5], [4, 7], [6]],
      [[0, 1, 2, 3, 5], [4, 7], [6]]]) = true) ∧
    (decide (fastSearch 3 13 [2, 1, 0, 3, 5, 4, 7, 6] = out1052) = true) ∧
    (decide (fastSearch 3 10 [5, 1, 3, 2, 0, 7, 4, 6] = out1053) = true) ∧
    (decide (fastSearch 3 10 [5, 1, 3, 0, 7, 2, 4, 6] = out1054) = true) := by decide +kernel

theorem checked1050 : fastSearch 3 12 [5, 3, 2, 1, 0, 7, 4, 6] = out1050 :=
  of_decide_eq_true checkedBatch1050.1

theorem next1051 : fastNext 3 [0, 1, 2, 3, 5, 4, 7, 6] = [[[0, 1, 2], [3], [5], [4], [7], [6]], [[0, 1, 2], [3, 5], [4], [7], [6]], [[0], [1], [2, 3, 5], [4], [7], [6]], [[0, 1, 2, 3, 5], [4], [7], [6]], [[0, 1], [2], [3], [5], [4, 7], [6]], [[0], [1, 2], [3], [5], [4, 7], [6]], [[0, 1, 2, 3], [5], [4, 7], [6]], [[0, 1], [2, 3, 5], [4, 7], [6]], [[0], [1, 2, 3, 5], [4, 7], [6]], [[0, 1, 2, 3, 5], [4, 7], [6]]] :=
  of_decide_eq_true checkedBatch1050.2.1

theorem checked1052 : fastSearch 3 13 [2, 1, 0, 3, 5, 4, 7, 6] = out1052 :=
  of_decide_eq_true checkedBatch1050.2.2.1

theorem checked1053 : fastSearch 3 10 [5, 1, 3, 2, 0, 7, 4, 6] = out1053 :=
  of_decide_eq_true checkedBatch1050.2.2.2.1

theorem checked1054 : fastSearch 3 10 [5, 1, 3, 0, 7, 2, 4, 6] = out1054 :=
  of_decide_eq_true checkedBatch1050.2.2.2.2

def out1055 : List Schedule := []

def out1056 : List Schedule := []

def out1057 : List Schedule := []

def out1058 : List Schedule := []

def out1059 : List Schedule := []

private theorem checkedBatch1055 :
    (decide (fastSearch 3 10 [1, 5, 3, 7, 2, 0, 4, 6] = out1055) = true) ∧
    (decide (fastSearch 3 10 [5, 1, 3, 0, 2, 7, 6, 4] = out1056) = true) ∧
    (decide (fastSearch 3 10 [1, 5, 3, 2, 0, 7, 6, 4] = out1057) = true) ∧
    (decide (fastSearch 3 10 [1, 5, 3, 0, 7, 2, 6, 4] = out1058) = true) ∧
    (decide (fastSearch 3 10 [5, 1, 3, 7, 2, 0, 6, 4] = out1059) = true) := by decide +kernel

theorem checked1055 : fastSearch 3 10 [1, 5, 3, 7, 2, 0, 4, 6] = out1055 :=
  of_decide_eq_true checkedBatch1055.1

theorem checked1056 : fastSearch 3 10 [5, 1, 3, 0, 2, 7, 6, 4] = out1056 :=
  of_decide_eq_true checkedBatch1055.2.1

theorem checked1057 : fastSearch 3 10 [1, 5, 3, 2, 0, 7, 6, 4] = out1057 :=
  of_decide_eq_true checkedBatch1055.2.2.1

theorem checked1058 : fastSearch 3 10 [1, 5, 3, 0, 7, 2, 6, 4] = out1058 :=
  of_decide_eq_true checkedBatch1055.2.2.2.1

theorem checked1059 : fastSearch 3 10 [5, 1, 3, 7, 2, 0, 6, 4] = out1059 :=
  of_decide_eq_true checkedBatch1055.2.2.2.2

end MarkedDeterminantCoverage3
