/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction51
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction51.checked1020
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1020 : List Schedule := []

def out1021 : List Schedule := []

def out1022 : List Schedule := []

def out1023 : List Schedule := []

def out1024 : List Schedule := []

private theorem checkedBatch1020 :
    (decide (fastSearch 7 9 [5, 0, 6, 2, 4, 3, 1, 7] = out1020) = true) ∧
    (decide (fastSearch 7 9 [5, 0, 6, 2, 3, 1, 7, 4] = out1021) = true) ∧
    (decide (fastSearch 7 9 [5, 0, 6, 2, 1, 7, 4, 3] = out1022) = true) ∧
    (decide (fastSearch 7 9 [5, 0, 2, 6, 7, 4, 3, 1] = out1023) = true) ∧
    (decide (fastSearch 7 9 [0, 5, 6, 2, 7, 4, 3, 1] = out1024) = true) := by decide +kernel

theorem checked1020 : fastSearch 7 9 [5, 0, 6, 2, 4, 3, 1, 7] = out1020 :=
  of_decide_eq_true checkedBatch1020.1

theorem checked1021 : fastSearch 7 9 [5, 0, 6, 2, 3, 1, 7, 4] = out1021 :=
  of_decide_eq_true checkedBatch1020.2.1

theorem checked1022 : fastSearch 7 9 [5, 0, 6, 2, 1, 7, 4, 3] = out1022 :=
  of_decide_eq_true checkedBatch1020.2.2.1

theorem checked1023 : fastSearch 7 9 [5, 0, 2, 6, 7, 4, 3, 1] = out1023 :=
  of_decide_eq_true checkedBatch1020.2.2.2.1

theorem checked1024 : fastSearch 7 9 [0, 5, 6, 2, 7, 4, 3, 1] = out1024 :=
  of_decide_eq_true checkedBatch1020.2.2.2.2

def out1025 : List Schedule := []

def out1027 : List Schedule := []

def out1028 : List Schedule := []

def out1029 : List Schedule := []

private theorem checkedBatch1025 :
    (decide (fastSearch 7 9 [5, 0, 6, 2, 7, 4, 3, 1] = out1025) = true) ∧
    (decide (fastNext 7 [0, 5, 2, 6, 1, 3, 4, 7] = [[[0, 5], [2, 6], [1], [3], [4], [7]],
      [[0, 5], [2], [6], [1, 3], [4], [7]],
      [[0], [5], [2, 6], [1, 3], [4], [7]],
      [[0, 5], [2], [6], [1], [3, 4], [7]],
      [[0], [5], [2, 6], [1], [3, 4], [7]],
      [[0], [5], [2], [6], [1, 3, 4], [7]],
      [[0, 5], [2, 6], [1, 3, 4], [7]],
      [[0, 5], [2, 6], [1, 3], [4, 7]],
      [[0, 5], [2, 6], [1], [3, 4, 7]],
      [[0, 5], [2], [6], [1, 3, 4, 7]],
      [[0], [5], [2, 6], [1, 3, 4, 7]],
      [[0, 5], [2, 6], [1, 3, 4, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [0, 5, 2, 1, 6, 4, 3, 7] = out1027) = true) ∧
    (decide (fastSearch 7 10 [0, 2, 5, 6, 1, 4, 3, 7] = out1028) = true) ∧
    (decide (fastSearch 7 10 [5, 2, 0, 6, 1, 4, 3, 7] = out1029) = true) := by decide +kernel

theorem checked1025 : fastSearch 7 9 [5, 0, 6, 2, 7, 4, 3, 1] = out1025 :=
  of_decide_eq_true checkedBatch1025.1

theorem next1026 : fastNext 7 [0, 5, 2, 6, 1, 3, 4, 7] = [[[0, 5], [2, 6], [1], [3], [4], [7]], [[0, 5], [2], [6], [1, 3], [4], [7]], [[0], [5], [2, 6], [1, 3], [4], [7]], [[0, 5], [2], [6], [1], [3, 4], [7]], [[0], [5], [2, 6], [1], [3, 4], [7]], [[0], [5], [2], [6], [1, 3, 4], [7]], [[0, 5], [2, 6], [1, 3, 4], [7]], [[0, 5], [2, 6], [1, 3], [4, 7]], [[0, 5], [2, 6], [1], [3, 4, 7]], [[0, 5], [2], [6], [1, 3, 4, 7]], [[0], [5], [2, 6], [1, 3, 4, 7]], [[0, 5], [2, 6], [1, 3, 4, 7]]] :=
  of_decide_eq_true checkedBatch1025.2.1

theorem checked1027 : fastSearch 7 10 [0, 5, 2, 1, 6, 4, 3, 7] = out1027 :=
  of_decide_eq_true checkedBatch1025.2.2.1

theorem checked1028 : fastSearch 7 10 [0, 2, 5, 6, 1, 4, 3, 7] = out1028 :=
  of_decide_eq_true checkedBatch1025.2.2.2.1

theorem checked1029 : fastSearch 7 10 [5, 2, 0, 6, 1, 4, 3, 7] = out1029 :=
  of_decide_eq_true checkedBatch1025.2.2.2.2

def out1030 : List Schedule := []

def out1031 : List Schedule := []

def out1032 : List Schedule := []

def out1033 : List Schedule := []

def out1034 : List Schedule := []

private theorem checkedBatch1030 :
    (decide (fastSearch 7 10 [5, 2, 0, 1, 6, 3, 7, 4] = out1030) = true) ∧
    (decide (fastSearch 7 10 [5, 2, 0, 1, 6, 7, 4, 3] = out1031) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 5, 6, 1, 7, 4, 3] = out1032) = true) ∧
    (decide (fastSearch 7 10 [0, 5, 2, 6, 1, 7, 4, 3] = out1033) = true) ∧
    (decide (fastSearch 7 10 [5, 2, 0, 6, 1, 7, 4, 3] = out1034) = true) := by decide +kernel

theorem checked1030 : fastSearch 7 10 [5, 2, 0, 1, 6, 3, 7, 4] = out1030 :=
  of_decide_eq_true checkedBatch1030.1

theorem checked1031 : fastSearch 7 10 [5, 2, 0, 1, 6, 7, 4, 3] = out1031 :=
  of_decide_eq_true checkedBatch1030.2.1

theorem checked1032 : fastSearch 7 10 [2, 0, 5, 6, 1, 7, 4, 3] = out1032 :=
  of_decide_eq_true checkedBatch1030.2.2.1

theorem checked1033 : fastSearch 7 10 [0, 5, 2, 6, 1, 7, 4, 3] = out1033 :=
  of_decide_eq_true checkedBatch1030.2.2.2.1

theorem checked1034 : fastSearch 7 10 [5, 2, 0, 6, 1, 7, 4, 3] = out1034 :=
  of_decide_eq_true checkedBatch1030.2.2.2.2

def out1036 : List Schedule := []

def out1038 : List Schedule := []

def out1039 : List Schedule := []

private theorem checkedBatch1035 :
    (decide (fastNext 7 [0, 2, 5, 1, 6, 3, 4, 7] = [[[0, 2, 5], [1], [6], [3], [4], [7]],
      [[0, 2], [5], [1, 6], [3], [4], [7]],
      [[0], [2, 5], [1, 6], [3], [4], [7]],
      [[0, 2], [5], [1], [6], [3, 4], [7]],
      [[0], [2, 5], [1], [6], [3, 4], [7]],
      [[0], [2], [5], [1, 6], [3, 4], [7]],
      [[0, 2, 5], [1, 6], [3, 4], [7]],
      [[0, 2, 5], [1], [6], [3], [4, 7]],
      [[0, 2, 5], [1], [6], [3, 4, 7]],
      [[0, 2], [5], [1, 6], [3, 4, 7]],
      [[0], [2, 5], [1, 6], [3, 4, 7]],
      [[0, 2, 5], [1, 6], [3, 4, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 5, 1, 6, 3, 7, 4] = out1036) = true) ∧
    (decide (fastNext 7 [0, 2, 1, 5, 3, 6, 4, 7] = [[[0, 2], [1, 5], [3], [6], [4], [7]],
      [[0, 2], [1], [5], [3, 6], [4], [7]],
      [[0], [2], [1, 5], [3, 6], [4], [7]],
      [[0, 2], [1, 5], [3, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 12 [2, 0, 5, 3, 1, 6, 4, 7] = out1038) = true) ∧
    (decide (fastSearch 7 12 [0, 2, 5, 3, 1, 4, 7, 6] = out1039) = true) := by decide +kernel

theorem next1035 : fastNext 7 [0, 2, 5, 1, 6, 3, 4, 7] = [[[0, 2, 5], [1], [6], [3], [4], [7]], [[0, 2], [5], [1, 6], [3], [4], [7]], [[0], [2, 5], [1, 6], [3], [4], [7]], [[0, 2], [5], [1], [6], [3, 4], [7]], [[0], [2, 5], [1], [6], [3, 4], [7]], [[0], [2], [5], [1, 6], [3, 4], [7]], [[0, 2, 5], [1, 6], [3, 4], [7]], [[0, 2, 5], [1], [6], [3], [4, 7]], [[0, 2, 5], [1], [6], [3, 4, 7]], [[0, 2], [5], [1, 6], [3, 4, 7]], [[0], [2, 5], [1, 6], [3, 4, 7]], [[0, 2, 5], [1, 6], [3, 4, 7]]] :=
  of_decide_eq_true checkedBatch1035.1

theorem checked1036 : fastSearch 7 11 [2, 0, 5, 1, 6, 3, 7, 4] = out1036 :=
  of_decide_eq_true checkedBatch1035.2.1

theorem next1037 : fastNext 7 [0, 2, 1, 5, 3, 6, 4, 7] = [[[0, 2], [1, 5], [3], [6], [4], [7]], [[0, 2], [1], [5], [3, 6], [4], [7]], [[0], [2], [1, 5], [3, 6], [4], [7]], [[0, 2], [1, 5], [3, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch1035.2.2.1

theorem checked1038 : fastSearch 7 12 [2, 0, 5, 3, 1, 6, 4, 7] = out1038 :=
  of_decide_eq_true checkedBatch1035.2.2.2.1

theorem checked1039 : fastSearch 7 12 [0, 2, 5, 3, 1, 4, 7, 6] = out1039 :=
  of_decide_eq_true checkedBatch1035.2.2.2.2

end MarkedDeterminantCoverage7
