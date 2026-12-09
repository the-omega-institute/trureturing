/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction41
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction41.checked820
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out820 : List Schedule := [[[[1], [3], [2, 5], [4], [0, 7], [6]], [[1, 3, 5], [2, 4], [7], [0], [6]], [[5], [3], [1], [4], [2, 7], [0, 6]], [[5], [3], [1, 4, 7], [2], [6], [0]], [[5], [3, 7], [4], [1], [2, 6], [0]], [[5, 7], [3], [4], [1, 6], [2], [0]], [[7], [5], [3, 4, 6], [1], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [3], [2, 5], [4], [0, 7], [6]], [[1], [3], [5], [2, 4, 7], [0], [6]], [[1], [3, 5], [7], [4], [2], [0, 6]], [[1, 5], [3, 7], [4], [2], [6], [0]], [[5], [1, 7], [3], [4], [2, 6], [0]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [3], [2, 5], [4], [0, 7], [6]], [[1], [3, 5], [2], [4], [7], [0, 6]], [[1], [5], [3], [2, 4, 7], [6], [0]], [[1, 5], [3, 7], [4], [2], [6], [0]], [[5], [1, 7], [3], [4], [2, 6], [0]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [3], [2, 5], [4], [0, 7], [6]], [[1], [3, 5], [2, 4, 7], [0, 6]], [[1, 5], [3, 7], [4], [2], [6], [0]], [[5], [1, 7], [3], [4], [2, 6], [0]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

def out821 : List Schedule := [[[[3], [1], [2], [0, 4, 7], [5], [6]], [[3], [1], [2, 7], [4], [0], [5, 6]], [[3], [1, 7], [2], [4], [0, 6], [5]], [[3], [7], [1, 2, 4, 6], [0, 5]], [[3, 7], [6], [4], [2], [1, 5], [0]], [[7], [3, 6], [4], [2, 5], [1], [0]], [[7], [6], [3, 4, 5], [2], [1], [0]]]]

def out822 : List Schedule := []

def out824 : List Schedule := []

private theorem checkedBatch820 :
    (decide (fastSearch 4 11 [1, 3, 2, 5, 4, 0, 7, 6] = out820) = true) ∧
    (decide (fastSearch 4 11 [3, 1, 2, 0, 4, 7, 5, 6] = out821) = true) ∧
    (decide (fastSearch 4 11 [3, 1, 2, 7, 5, 4, 0, 6] = out822) = true) ∧
    (decide (fastNext 4 [1, 3, 2, 0, 4, 5, 7, 6] = [[[1], [3], [2], [0, 4, 5], [7], [6]],
      [[1, 3], [2], [0], [4], [5, 7], [6]],
      [[1, 3], [2], [0, 4, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 4 12 [1, 3, 2, 0, 5, 4, 7, 6] = out824) = true) := by decide +kernel

theorem checked820 : fastSearch 4 11 [1, 3, 2, 5, 4, 0, 7, 6] = out820 :=
  of_decide_eq_true checkedBatch820.1

theorem checked821 : fastSearch 4 11 [3, 1, 2, 0, 4, 7, 5, 6] = out821 :=
  of_decide_eq_true checkedBatch820.2.1

theorem checked822 : fastSearch 4 11 [3, 1, 2, 7, 5, 4, 0, 6] = out822 :=
  of_decide_eq_true checkedBatch820.2.2.1

theorem next823 : fastNext 4 [1, 3, 2, 0, 4, 5, 7, 6] = [[[1], [3], [2], [0, 4, 5], [7], [6]], [[1, 3], [2], [0], [4], [5, 7], [6]], [[1, 3], [2], [0, 4, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch820.2.2.2.1

theorem checked824 : fastSearch 4 12 [1, 3, 2, 0, 5, 4, 7, 6] = out824 :=
  of_decide_eq_true checkedBatch820.2.2.2.2

def out825 : List Schedule := []

def out826 : List Schedule := [[[[2], [7], [3], [1, 4], [0, 5, 6]], [[2, 7], [3], [4], [1, 6], [5], [0]], [[7], [2, 3], [4], [6], [1, 5], [0]], [[7], [3], [2, 4, 6], [5], [1], [0]], [[7], [3, 6], [4], [2, 5], [1], [0]], [[7], [6], [3, 4, 5], [2], [1], [0]]]]

def out827 : List Schedule := [[[[2], [3], [1, 7], [4], [5], [0, 6]], [[2, 3, 7], [1, 4], [5], [6], [0]], [[7], [3], [2], [4], [1, 5, 6], [0]], [[7], [3], [2, 4, 6], [5], [1], [0]], [[7], [3, 6], [4], [2, 5], [1], [0]], [[7], [6], [3, 4, 5], [2], [1], [0]]]]

def out828 : List Schedule := []

def out829 : List Schedule := []

private theorem checkedBatch825 :
    (decide (fastSearch 4 12 [1, 5, 4, 3, 2, 0, 7, 6] = out825) = true) ∧
    (decide (fastSearch 4 9 [2, 7, 3, 1, 4, 0, 5, 6] = out826) = true) ∧
    (decide (fastSearch 4 9 [2, 3, 1, 7, 4, 5, 0, 6] = out827) = true) ∧
    (decide (fastSearch 4 9 [2, 1, 7, 3, 4, 5, 0, 6] = out828) = true) ∧
    (decide (fastSearch 4 9 [2, 3, 1, 7, 4, 0, 6, 5] = out829) = true) := by decide +kernel

theorem checked825 : fastSearch 4 12 [1, 5, 4, 3, 2, 0, 7, 6] = out825 :=
  of_decide_eq_true checkedBatch825.1

theorem checked826 : fastSearch 4 9 [2, 7, 3, 1, 4, 0, 5, 6] = out826 :=
  of_decide_eq_true checkedBatch825.2.1

theorem checked827 : fastSearch 4 9 [2, 3, 1, 7, 4, 5, 0, 6] = out827 :=
  of_decide_eq_true checkedBatch825.2.2.1

theorem checked828 : fastSearch 4 9 [2, 1, 7, 3, 4, 5, 0, 6] = out828 :=
  of_decide_eq_true checkedBatch825.2.2.2.1

theorem checked829 : fastSearch 4 9 [2, 3, 1, 7, 4, 0, 6, 5] = out829 :=
  of_decide_eq_true checkedBatch825.2.2.2.2

def out830 : List Schedule := []

def out831 : List Schedule := []

def out833 : List Schedule := []

private theorem checkedBatch830 :
    (decide (fastSearch 4 9 [2, 1, 3, 7, 4, 6, 5, 0] = out830) = true) ∧
    (decide (fastSearch 4 9 [2, 7, 3, 1, 4, 6, 5, 0] = out831) = true) ∧
    (decide (fastNext 4 [2, 1, 3, 7, 4, 0, 5, 6] = [[[2], [1, 3, 7], [4], [0], [5], [6]],
      [[2], [1, 3], [7], [4], [0, 5], [6]],
      [[2], [1], [3, 7], [4], [0, 5], [6]],
      [[2], [1, 3], [7], [4], [0], [5, 6]],
      [[2], [1], [3, 7], [4], [0], [5, 6]],
      [[2], [1], [3], [7], [4], [0, 5, 6]],
      [[2], [1, 3, 7], [4], [0, 5, 6]]]) = true) ∧
    (decide (fastSearch 4 10 [2, 3, 1, 7, 4, 0, 6, 5] = out833) = true) ∧
    (decide (fastNext 4 [2, 1, 3, 0, 4, 7, 5, 6] = [[[2], [1], [3], [0, 4, 7], [5], [6]],
      [[2], [1, 3], [0], [4], [7], [5, 6]],
      [[2], [1, 3], [0, 4, 7], [5, 6]]]) = true) := by decide +kernel

theorem checked830 : fastSearch 4 9 [2, 1, 3, 7, 4, 6, 5, 0] = out830 :=
  of_decide_eq_true checkedBatch830.1

theorem checked831 : fastSearch 4 9 [2, 7, 3, 1, 4, 6, 5, 0] = out831 :=
  of_decide_eq_true checkedBatch830.2.1

theorem next832 : fastNext 4 [2, 1, 3, 7, 4, 0, 5, 6] = [[[2], [1, 3, 7], [4], [0], [5], [6]], [[2], [1, 3], [7], [4], [0, 5], [6]], [[2], [1], [3, 7], [4], [0, 5], [6]], [[2], [1, 3], [7], [4], [0], [5, 6]], [[2], [1], [3, 7], [4], [0], [5, 6]], [[2], [1], [3], [7], [4], [0, 5, 6]], [[2], [1, 3, 7], [4], [0, 5, 6]]] :=
  of_decide_eq_true checkedBatch830.2.2.1

theorem checked833 : fastSearch 4 10 [2, 3, 1, 7, 4, 0, 6, 5] = out833 :=
  of_decide_eq_true checkedBatch830.2.2.2.1

theorem next834 : fastNext 4 [2, 1, 3, 0, 4, 7, 5, 6] = [[[2], [1], [3], [0, 4, 7], [5], [6]], [[2], [1, 3], [0], [4], [7], [5, 6]], [[2], [1, 3], [0, 4, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch830.2.2.2.2

def out835 : List Schedule := []

def out836 : List Schedule := []

def out837 : List Schedule := []

def out838 : List Schedule := []

def out839 : List Schedule := [[[[1], [2, 7], [0], [4], [3, 6], [5]], [[1], [7], [2], [0, 4, 6], [3], [5]], [[1, 7], [2, 6], [4], [0], [3], [5]], [[7], [1], [6], [2, 4], [0, 3, 5]], [[7], [1, 6], [4], [2, 5], [3], [0]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

private theorem checkedBatch835 :
    (decide (fastSearch 4 10 [2, 1, 7, 0, 4, 3, 5, 6] = out835) = true) ∧
    (decide (fastSearch 4 10 [2, 1, 0, 7, 4, 5, 3, 6] = out836) = true) ∧
    (decide (fastSearch 4 10 [1, 2, 7, 0, 4, 5, 3, 6] = out837) = true) ∧
    (decide (fastSearch 4 10 [2, 1, 0, 7, 4, 3, 6, 5] = out838) = true) ∧
    (decide (fastSearch 4 10 [1, 2, 7, 0, 4, 3, 6, 5] = out839) = true) := by decide +kernel

theorem checked835 : fastSearch 4 10 [2, 1, 7, 0, 4, 3, 5, 6] = out835 :=
  of_decide_eq_true checkedBatch835.1

theorem checked836 : fastSearch 4 10 [2, 1, 0, 7, 4, 5, 3, 6] = out836 :=
  of_decide_eq_true checkedBatch835.2.1

theorem checked837 : fastSearch 4 10 [1, 2, 7, 0, 4, 5, 3, 6] = out837 :=
  of_decide_eq_true checkedBatch835.2.2.1

theorem checked838 : fastSearch 4 10 [2, 1, 0, 7, 4, 3, 6, 5] = out838 :=
  of_decide_eq_true checkedBatch835.2.2.2.1

theorem checked839 : fastSearch 4 10 [1, 2, 7, 0, 4, 3, 6, 5] = out839 :=
  of_decide_eq_true checkedBatch835.2.2.2.2

end MarkedDeterminantCoverage4
