/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction41
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction41.checked820
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out820 : List Schedule := []

def out821 : List Schedule := []

def out822 : List Schedule := []

def out823 : List Schedule := []

private theorem checkedBatch820 :
    (decide (fastSearch 0 9 [2, 0, 6, 1, 7, 5, 4, 3] = out820) = true) ∧
    (decide (fastSearch 0 9 [6, 2, 0, 1, 7, 5, 4, 3] = out821) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 2, 7, 1, 5, 4, 3] = out822) = true) ∧
    (decide (fastSearch 0 9 [6, 2, 0, 7, 1, 5, 4, 3] = out823) = true) ∧
    (decide (fastNext 0 [0, 2, 6, 1, 7, 3, 4, 5] = [[[0], [2, 6], [1, 7], [3], [4], [5]],
      [[0], [2, 6], [1], [7], [3, 4], [5]],
      [[0], [2], [6], [1, 7], [3, 4], [5]],
      [[0, 2, 6], [1, 7], [3, 4], [5]],
      [[0], [2, 6], [1], [7], [3], [4, 5]],
      [[0], [2], [6], [1, 7], [3], [4, 5]],
      [[0, 2, 6], [1, 7], [3], [4, 5]],
      [[0], [2], [6], [1], [7], [3, 4, 5]],
      [[0, 2], [6], [1], [7], [3, 4, 5]],
      [[0, 2, 6], [1], [7], [3, 4, 5]],
      [[0], [2, 6], [1, 7], [3, 4, 5]],
      [[0, 2, 6], [1, 7], [3, 4, 5]]]) = true) := by decide +kernel

theorem checked820 : fastSearch 0 9 [2, 0, 6, 1, 7, 5, 4, 3] = out820 :=
  of_decide_eq_true checkedBatch820.1

theorem checked821 : fastSearch 0 9 [6, 2, 0, 1, 7, 5, 4, 3] = out821 :=
  of_decide_eq_true checkedBatch820.2.1

theorem checked822 : fastSearch 0 9 [0, 6, 2, 7, 1, 5, 4, 3] = out822 :=
  of_decide_eq_true checkedBatch820.2.2.1

theorem checked823 : fastSearch 0 9 [6, 2, 0, 7, 1, 5, 4, 3] = out823 :=
  of_decide_eq_true checkedBatch820.2.2.2.1

theorem next824 : fastNext 0 [0, 2, 6, 1, 7, 3, 4, 5] = [[[0], [2, 6], [1, 7], [3], [4], [5]], [[0], [2, 6], [1], [7], [3, 4], [5]], [[0], [2], [6], [1, 7], [3, 4], [5]], [[0, 2, 6], [1, 7], [3, 4], [5]], [[0], [2, 6], [1], [7], [3], [4, 5]], [[0], [2], [6], [1, 7], [3], [4, 5]], [[0, 2, 6], [1, 7], [3], [4, 5]], [[0], [2], [6], [1], [7], [3, 4, 5]], [[0, 2], [6], [1], [7], [3, 4, 5]], [[0, 2, 6], [1], [7], [3, 4, 5]], [[0], [2, 6], [1, 7], [3, 4, 5]], [[0, 2, 6], [1, 7], [3, 4, 5]]] :=
  of_decide_eq_true checkedBatch820.2.2.2.2

def out825 : List Schedule := []

def out826 : List Schedule := []

def out827 : List Schedule := []

private theorem checkedBatch825 :
    (decide (fastSearch 0 10 [0, 2, 6, 1, 3, 7, 5, 4] = out825) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 1, 6, 7, 3, 5, 4] = out826) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 6, 1, 7, 3, 5, 4] = out827) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 6, 3, 7, 4, 5] = [[[0], [2], [1, 6], [3, 7], [4], [5]],
      [[0], [2], [1, 6], [3], [7], [4, 5]],
      [[0], [2], [1], [6], [3, 7], [4, 5]],
      [[0, 2], [1, 6], [3, 7], [4, 5]]]) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 3, 6, 4, 7, 5] = [[[0], [2], [1, 3, 6], [4], [7], [5]],
      [[0, 2], [1, 3, 6], [4], [7], [5]],
      [[0], [2], [1, 3], [6], [4, 7], [5]],
      [[0], [2], [1], [3, 6], [4, 7], [5]]]) = true) := by decide +kernel

theorem checked825 : fastSearch 0 10 [0, 2, 6, 1, 3, 7, 5, 4] = out825 :=
  of_decide_eq_true checkedBatch825.1

theorem checked826 : fastSearch 0 10 [0, 2, 1, 6, 7, 3, 5, 4] = out826 :=
  of_decide_eq_true checkedBatch825.2.1

theorem checked827 : fastSearch 0 10 [2, 0, 6, 1, 7, 3, 5, 4] = out827 :=
  of_decide_eq_true checkedBatch825.2.2.1

theorem next828 : fastNext 0 [0, 2, 1, 6, 3, 7, 4, 5] = [[[0], [2], [1, 6], [3, 7], [4], [5]], [[0], [2], [1, 6], [3], [7], [4, 5]], [[0], [2], [1], [6], [3, 7], [4, 5]], [[0, 2], [1, 6], [3, 7], [4, 5]]] :=
  of_decide_eq_true checkedBatch825.2.2.2.1

theorem next829 : fastNext 0 [0, 2, 1, 3, 6, 4, 7, 5] = [[[0], [2], [1, 3, 6], [4], [7], [5]], [[0, 2], [1, 3, 6], [4], [7], [5]], [[0], [2], [1, 3], [6], [4, 7], [5]], [[0], [2], [1], [3, 6], [4, 7], [5]]] :=
  of_decide_eq_true checkedBatch825.2.2.2.2

def out830 : List Schedule := []

def out831 : List Schedule := []

def out833 : List Schedule := []

def out834 : List Schedule := []

private theorem checkedBatch830 :
    (decide (fastSearch 0 12 [2, 0, 3, 1, 6, 4, 7, 5] = out830) = true) ∧
    (decide (fastSearch 0 12 [2, 0, 6, 4, 3, 1, 7, 5] = out831) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 3, 4, 6, 5, 7] = [[[0], [2], [1, 3, 4], [6], [5], [7]],
      [[0, 2], [1, 3, 4], [6], [5], [7]],
      [[0], [2], [1, 3], [4, 6], [5], [7]],
      [[0], [2], [1], [3, 4, 6], [5], [7]],
      [[0, 2], [1], [3, 4, 6], [5], [7]],
      [[0, 2], [1, 3, 4, 6], [5], [7]],
      [[0], [2], [1, 3], [4], [6], [5, 7]],
      [[0], [2], [1], [3, 4], [6], [5, 7]],
      [[0], [2], [1], [3], [4, 6], [5, 7]],
      [[0, 2], [1, 3], [4, 6], [5, 7]],
      [[0, 2], [1, 3, 4, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 3, 6, 1, 2, 5, 7] = out833) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 3, 1, 6, 5, 2, 7] = out834) = true) := by decide +kernel

theorem checked830 : fastSearch 0 12 [2, 0, 3, 1, 6, 4, 7, 5] = out830 :=
  of_decide_eq_true checkedBatch830.1

theorem checked831 : fastSearch 0 12 [2, 0, 6, 4, 3, 1, 7, 5] = out831 :=
  of_decide_eq_true checkedBatch830.2.1

theorem next832 : fastNext 0 [0, 2, 1, 3, 4, 6, 5, 7] = [[[0], [2], [1, 3, 4], [6], [5], [7]], [[0, 2], [1, 3, 4], [6], [5], [7]], [[0], [2], [1, 3], [4, 6], [5], [7]], [[0], [2], [1], [3, 4, 6], [5], [7]], [[0, 2], [1], [3, 4, 6], [5], [7]], [[0, 2], [1, 3, 4, 6], [5], [7]], [[0], [2], [1, 3], [4], [6], [5, 7]], [[0], [2], [1], [3, 4], [6], [5, 7]], [[0], [2], [1], [3], [4, 6], [5, 7]], [[0, 2], [1, 3], [4, 6], [5, 7]], [[0, 2], [1, 3, 4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch830.2.2.1

theorem checked833 : fastSearch 0 10 [0, 4, 3, 6, 1, 2, 5, 7] = out833 :=
  of_decide_eq_true checkedBatch830.2.2.2.1

theorem checked834 : fastSearch 0 10 [0, 4, 3, 1, 6, 5, 2, 7] = out834 :=
  of_decide_eq_true checkedBatch830.2.2.2.2

def out835 : List Schedule := []

def out836 : List Schedule := []

def out837 : List Schedule := []

def out838 : List Schedule := []

def out839 : List Schedule := []

private theorem checkedBatch835 :
    (decide (fastSearch 0 9 [0, 6, 4, 3, 1, 5, 2, 7] = out835) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 3, 6, 5, 1, 2, 7] = out836) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 6, 4, 5, 1, 2, 7] = out837) = true) ∧
    (decide (fastSearch 0 9 [6, 4, 3, 0, 5, 1, 2, 7] = out838) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 3, 6, 1, 5, 7, 2] = out839) = true) := by decide +kernel

theorem checked835 : fastSearch 0 9 [0, 6, 4, 3, 1, 5, 2, 7] = out835 :=
  of_decide_eq_true checkedBatch835.1

theorem checked836 : fastSearch 0 9 [0, 4, 3, 6, 5, 1, 2, 7] = out836 :=
  of_decide_eq_true checkedBatch835.2.1

theorem checked837 : fastSearch 0 9 [0, 3, 6, 4, 5, 1, 2, 7] = out837 :=
  of_decide_eq_true checkedBatch835.2.2.1

theorem checked838 : fastSearch 0 9 [6, 4, 3, 0, 5, 1, 2, 7] = out838 :=
  of_decide_eq_true checkedBatch835.2.2.2.1

theorem checked839 : fastSearch 0 9 [0, 4, 3, 6, 1, 5, 7, 2] = out839 :=
  of_decide_eq_true checkedBatch835.2.2.2.2

end MarkedDeterminantCoverage0
