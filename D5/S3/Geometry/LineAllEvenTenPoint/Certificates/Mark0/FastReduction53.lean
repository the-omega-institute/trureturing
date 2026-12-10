/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction53
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction53.checked1060
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1060 : List Schedule := []

def out1061 : List Schedule := []

def out1062 : List Schedule := []

def out1063 : List Schedule := []

def out1064 : List Schedule := []

private theorem checkedBatch1060 :
    (decide (fastSearch 0 9 [0, 4, 6, 3, 2, 1, 7, 5] = out1060) = true) ∧
    (decide (fastSearch 0 9 [4, 0, 6, 3, 2, 1, 7, 5] = out1061) = true) ∧
    (decide (fastSearch 0 9 [6, 4, 0, 3, 2, 1, 7, 5] = out1062) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 4, 1, 2, 7, 3, 5] = out1063) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 6, 2, 1, 7, 3, 5] = out1064) = true) := by decide +kernel

theorem checked1060 : fastSearch 0 9 [0, 4, 6, 3, 2, 1, 7, 5] = out1060 :=
  of_decide_eq_true checkedBatch1060.1

theorem checked1061 : fastSearch 0 9 [4, 0, 6, 3, 2, 1, 7, 5] = out1061 :=
  of_decide_eq_true checkedBatch1060.2.1

theorem checked1062 : fastSearch 0 9 [6, 4, 0, 3, 2, 1, 7, 5] = out1062 :=
  of_decide_eq_true checkedBatch1060.2.2.1

theorem checked1063 : fastSearch 0 9 [0, 6, 4, 1, 2, 7, 3, 5] = out1063 :=
  of_decide_eq_true checkedBatch1060.2.2.2.1

theorem checked1064 : fastSearch 0 9 [0, 4, 6, 2, 1, 7, 3, 5] = out1064 :=
  of_decide_eq_true checkedBatch1060.2.2.2.2

def out1065 : List Schedule := []

def out1066 : List Schedule := []

def out1067 : List Schedule := []

def out1068 : List Schedule := []

def out1069 : List Schedule := []

private theorem checkedBatch1065 :
    (decide (fastSearch 0 9 [6, 4, 0, 2, 1, 7, 3, 5] = out1065) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 6, 1, 7, 3, 2, 5] = out1066) = true) ∧
    (decide (fastSearch 0 9 [4, 0, 6, 1, 7, 3, 2, 5] = out1067) = true) ∧
    (decide (fastSearch 0 9 [6, 4, 0, 1, 7, 3, 2, 5] = out1068) = true) ∧
    (decide (fastSearch 0 9 [4, 0, 6, 7, 3, 2, 1, 5] = out1069) = true) := by decide +kernel

theorem checked1065 : fastSearch 0 9 [6, 4, 0, 2, 1, 7, 3, 5] = out1065 :=
  of_decide_eq_true checkedBatch1065.1

theorem checked1066 : fastSearch 0 9 [0, 4, 6, 1, 7, 3, 2, 5] = out1066 :=
  of_decide_eq_true checkedBatch1065.2.1

theorem checked1067 : fastSearch 0 9 [4, 0, 6, 1, 7, 3, 2, 5] = out1067 :=
  of_decide_eq_true checkedBatch1065.2.2.1

theorem checked1068 : fastSearch 0 9 [6, 4, 0, 1, 7, 3, 2, 5] = out1068 :=
  of_decide_eq_true checkedBatch1065.2.2.2.1

theorem checked1069 : fastSearch 0 9 [4, 0, 6, 7, 3, 2, 1, 5] = out1069 :=
  of_decide_eq_true checkedBatch1065.2.2.2.2

def out1070 : List Schedule := []

def out1072 : List Schedule := []

def out1073 : List Schedule := []

def out1074 : List Schedule := []

private theorem checkedBatch1070 :
    (decide (fastSearch 0 9 [6, 4, 0, 7, 3, 2, 1, 5] = out1070) = true) ∧
    (decide (fastNext 0 [0, 4, 6, 1, 2, 3, 7, 5] = [[[0], [4, 6], [1, 2], [3], [7], [5]],
      [[0], [4, 6], [1], [2, 3], [7], [5]],
      [[0], [4], [6], [1, 2, 3], [7], [5]],
      [[0, 4], [6], [1, 2, 3], [7], [5]],
      [[0, 4, 6], [1, 2, 3], [7], [5]],
      [[0], [4, 6], [1], [2], [3, 7], [5]],
      [[0], [4], [6], [1, 2], [3, 7], [5]],
      [[0, 4, 6], [1, 2], [3, 7], [5]],
      [[0], [4], [6], [1], [2, 3, 7], [5]],
      [[0, 4], [6], [1], [2, 3, 7], [5]],
      [[0, 4, 6], [1], [2, 3, 7], [5]],
      [[0, 4], [6], [1, 2, 3, 7], [5]],
      [[0, 4, 6], [1, 2, 3, 7], [5]]]) = true) ∧
    (decide (fastSearch 0 10 [4, 0, 6, 1, 3, 2, 7, 5] = out1072) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 1, 6, 2, 7, 5, 3] = out1073) = true) ∧
    (decide (fastSearch 0 10 [4, 0, 1, 6, 2, 7, 5, 3] = out1074) = true) := by decide +kernel

theorem checked1070 : fastSearch 0 9 [6, 4, 0, 7, 3, 2, 1, 5] = out1070 :=
  of_decide_eq_true checkedBatch1070.1

theorem next1071 : fastNext 0 [0, 4, 6, 1, 2, 3, 7, 5] = [[[0], [4, 6], [1, 2], [3], [7], [5]], [[0], [4, 6], [1], [2, 3], [7], [5]], [[0], [4], [6], [1, 2, 3], [7], [5]], [[0, 4], [6], [1, 2, 3], [7], [5]], [[0, 4, 6], [1, 2, 3], [7], [5]], [[0], [4, 6], [1], [2], [3, 7], [5]], [[0], [4], [6], [1, 2], [3, 7], [5]], [[0, 4, 6], [1, 2], [3, 7], [5]], [[0], [4], [6], [1], [2, 3, 7], [5]], [[0, 4], [6], [1], [2, 3, 7], [5]], [[0, 4, 6], [1], [2, 3, 7], [5]], [[0, 4], [6], [1, 2, 3, 7], [5]], [[0, 4, 6], [1, 2, 3, 7], [5]]] :=
  of_decide_eq_true checkedBatch1070.2.1

theorem checked1072 : fastSearch 0 10 [4, 0, 6, 1, 3, 2, 7, 5] = out1072 :=
  of_decide_eq_true checkedBatch1070.2.2.1

theorem checked1073 : fastSearch 0 10 [0, 4, 1, 6, 2, 7, 5, 3] = out1073 :=
  of_decide_eq_true checkedBatch1070.2.2.2.1

theorem checked1074 : fastSearch 0 10 [4, 0, 1, 6, 2, 7, 5, 3] = out1074 :=
  of_decide_eq_true checkedBatch1070.2.2.2.2

def out1075 : List Schedule := []

def out1076 : List Schedule := []

def out1078 : List Schedule := []

def out1079 : List Schedule := []

private theorem checkedBatch1075 :
    (decide (fastSearch 0 10 [4, 0, 1, 6, 7, 5, 3, 2] = out1075) = true) ∧
    (decide (fastSearch 0 10 [4, 0, 6, 1, 7, 5, 3, 2] = out1076) = true) ∧
    (decide (fastNext 0 [0, 4, 1, 6, 2, 3, 5, 7] = [[[0], [4], [1, 6], [2, 3], [5], [7]],
      [[0], [4], [1, 6], [2], [3, 5], [7]],
      [[0], [4], [1], [6], [2, 3, 5], [7]],
      [[0, 4], [1], [6], [2, 3, 5], [7]],
      [[0], [4], [1, 6], [2], [3], [5, 7]],
      [[0], [4], [1], [6], [2, 3], [5, 7]],
      [[0, 4], [1, 6], [2, 3], [5, 7]],
      [[0], [4], [1], [6], [2], [3, 5, 7]],
      [[0, 4], [1], [6], [2], [3, 5, 7]],
      [[0, 4], [1], [6], [2, 3, 5, 7]],
      [[0, 4], [1, 6], [2, 3, 5, 7]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 6, 2, 1, 5, 3, 7] = out1078) = true) ∧
    (decide (fastSearch 0 10 [4, 0, 6, 2, 1, 5, 3, 7] = out1079) = true) := by decide +kernel

theorem checked1075 : fastSearch 0 10 [4, 0, 1, 6, 7, 5, 3, 2] = out1075 :=
  of_decide_eq_true checkedBatch1075.1

theorem checked1076 : fastSearch 0 10 [4, 0, 6, 1, 7, 5, 3, 2] = out1076 :=
  of_decide_eq_true checkedBatch1075.2.1

theorem next1077 : fastNext 0 [0, 4, 1, 6, 2, 3, 5, 7] = [[[0], [4], [1, 6], [2, 3], [5], [7]], [[0], [4], [1, 6], [2], [3, 5], [7]], [[0], [4], [1], [6], [2, 3, 5], [7]], [[0, 4], [1], [6], [2, 3, 5], [7]], [[0], [4], [1, 6], [2], [3], [5, 7]], [[0], [4], [1], [6], [2, 3], [5, 7]], [[0, 4], [1, 6], [2, 3], [5, 7]], [[0], [4], [1], [6], [2], [3, 5, 7]], [[0, 4], [1], [6], [2], [3, 5, 7]], [[0, 4], [1], [6], [2, 3, 5, 7]], [[0, 4], [1, 6], [2, 3, 5, 7]]] :=
  of_decide_eq_true checkedBatch1075.2.2.1

theorem checked1078 : fastSearch 0 10 [0, 4, 6, 2, 1, 5, 3, 7] = out1078 :=
  of_decide_eq_true checkedBatch1075.2.2.2.1

theorem checked1079 : fastSearch 0 10 [4, 0, 6, 2, 1, 5, 3, 7] = out1079 :=
  of_decide_eq_true checkedBatch1075.2.2.2.2

end MarkedDeterminantCoverage0
