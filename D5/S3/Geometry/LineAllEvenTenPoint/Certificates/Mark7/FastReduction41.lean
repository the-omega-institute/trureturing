/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction41
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction41.checked820
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out820 : List Schedule := []

def out822 : List Schedule := []

def out823 : List Schedule := []

def out824 : List Schedule := []

private theorem checkedBatch820 :
    (decide (fastSearch 7 11 [2, 1, 6, 5, 3, 0, 7, 4] = out820) = true) ∧
    (decide (fastNext 7 [1, 2, 0, 3, 5, 6, 4, 7] = [[[1, 2], [0, 3], [5], [6], [4], [7]],
      [[1, 2], [0], [3, 5], [6], [4], [7]],
      [[1], [2], [0, 3, 5], [6], [4], [7]],
      [[1, 2], [0], [3], [5, 6], [4], [7]],
      [[1], [2], [0, 3], [5, 6], [4], [7]],
      [[1], [2], [0], [3, 5, 6], [4], [7]],
      [[1], [2], [0, 3, 5], [6], [4, 7]],
      [[1, 2], [0, 3], [5, 6], [4, 7]],
      [[1], [2], [0], [3, 5, 6], [4, 7]],
      [[1], [2], [0, 3, 5, 6], [4, 7]],
      [[1, 2], [0, 3, 5, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [1, 3, 0, 2, 6, 5, 4, 7] = out822) = true) ∧
    (decide (fastSearch 7 11 [1, 0, 3, 6, 5, 2, 4, 7] = out823) = true) ∧
    (decide (fastSearch 7 11 [1, 0, 3, 6, 5, 2, 7, 4] = out824) = true) := by decide +kernel

theorem checked820 : fastSearch 7 11 [2, 1, 6, 5, 3, 0, 7, 4] = out820 :=
  of_decide_eq_true checkedBatch820.1

theorem next821 : fastNext 7 [1, 2, 0, 3, 5, 6, 4, 7] = [[[1, 2], [0, 3], [5], [6], [4], [7]], [[1, 2], [0], [3, 5], [6], [4], [7]], [[1], [2], [0, 3, 5], [6], [4], [7]], [[1, 2], [0], [3], [5, 6], [4], [7]], [[1], [2], [0, 3], [5, 6], [4], [7]], [[1], [2], [0], [3, 5, 6], [4], [7]], [[1], [2], [0, 3, 5], [6], [4, 7]], [[1, 2], [0, 3], [5, 6], [4, 7]], [[1], [2], [0], [3, 5, 6], [4, 7]], [[1], [2], [0, 3, 5, 6], [4, 7]], [[1, 2], [0, 3, 5, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch820.2.1

theorem checked822 : fastSearch 7 11 [1, 3, 0, 2, 6, 5, 4, 7] = out822 :=
  of_decide_eq_true checkedBatch820.2.2.1

theorem checked823 : fastSearch 7 11 [1, 0, 3, 6, 5, 2, 4, 7] = out823 :=
  of_decide_eq_true checkedBatch820.2.2.2.1

theorem checked824 : fastSearch 7 11 [1, 0, 3, 6, 5, 2, 7, 4] = out824 :=
  of_decide_eq_true checkedBatch820.2.2.2.2

def out826 : List Schedule := []

def out827 : List Schedule := []

def out828 : List Schedule := []

def out829 : List Schedule := []

private theorem checkedBatch825 :
    (decide (fastNext 7 [1, 0, 3, 2, 5, 6, 4, 7] = [[[1], [0, 3], [2, 5], [6], [4], [7]],
      [[1], [0, 3], [2], [5, 6], [4], [7]],
      [[1], [0], [3], [2, 5, 6], [4], [7]],
      [[1], [0], [3], [2, 5, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [1, 5, 2, 0, 3, 6, 4, 7] = out826) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 0, 6, 5, 3, 4, 7] = out827) = true) ∧
    (decide (fastSearch 7 10 [1, 2, 6, 5, 0, 3, 4, 7] = out828) = true) ∧
    (decide (fastSearch 7 10 [1, 2, 0, 6, 5, 4, 3, 7] = out829) = true) := by decide +kernel

theorem next825 : fastNext 7 [1, 0, 3, 2, 5, 6, 4, 7] = [[[1], [0, 3], [2, 5], [6], [4], [7]], [[1], [0, 3], [2], [5, 6], [4], [7]], [[1], [0], [3], [2, 5, 6], [4], [7]], [[1], [0], [3], [2, 5, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch825.1

theorem checked826 : fastSearch 7 11 [1, 5, 2, 0, 3, 6, 4, 7] = out826 :=
  of_decide_eq_true checkedBatch825.2.1

theorem checked827 : fastSearch 7 10 [2, 1, 0, 6, 5, 3, 4, 7] = out827 :=
  of_decide_eq_true checkedBatch825.2.2.1

theorem checked828 : fastSearch 7 10 [1, 2, 6, 5, 0, 3, 4, 7] = out828 :=
  of_decide_eq_true checkedBatch825.2.2.2.1

theorem checked829 : fastSearch 7 10 [1, 2, 0, 6, 5, 4, 3, 7] = out829 :=
  of_decide_eq_true checkedBatch825.2.2.2.2

def out830 : List Schedule := []

def out831 : List Schedule := []

def out832 : List Schedule := []

def out833 : List Schedule := []

def out834 : List Schedule := []

private theorem checkedBatch830 :
    (decide (fastSearch 7 10 [2, 1, 6, 5, 0, 4, 3, 7] = out830) = true) ∧
    (decide (fastSearch 7 10 [1, 2, 6, 5, 0, 3, 7, 4] = out831) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 5, 0, 6, 7, 4, 3] = out832) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 0, 6, 5, 7, 4, 3] = out833) = true) ∧
    (decide (fastSearch 7 10 [1, 2, 6, 5, 0, 7, 4, 3] = out834) = true) := by decide +kernel

theorem checked830 : fastSearch 7 10 [2, 1, 6, 5, 0, 4, 3, 7] = out830 :=
  of_decide_eq_true checkedBatch830.1

theorem checked831 : fastSearch 7 10 [1, 2, 6, 5, 0, 3, 7, 4] = out831 :=
  of_decide_eq_true checkedBatch830.2.1

theorem checked832 : fastSearch 7 10 [2, 1, 5, 0, 6, 7, 4, 3] = out832 :=
  of_decide_eq_true checkedBatch830.2.2.1

theorem checked833 : fastSearch 7 10 [2, 1, 0, 6, 5, 7, 4, 3] = out833 :=
  of_decide_eq_true checkedBatch830.2.2.2.1

theorem checked834 : fastSearch 7 10 [1, 2, 6, 5, 0, 7, 4, 3] = out834 :=
  of_decide_eq_true checkedBatch830.2.2.2.2

def out835 : List Schedule := []

def out837 : List Schedule := []

def out838 : List Schedule := []

def out839 : List Schedule := []

private theorem checkedBatch835 :
    (decide (fastSearch 7 10 [2, 1, 6, 5, 0, 7, 4, 3] = out835) = true) ∧
    (decide (fastNext 7 [1, 2, 0, 5, 6, 3, 4, 7] = [[[1, 2], [0, 5], [6], [3], [4], [7]],
      [[1, 2], [0], [5, 6], [3], [4], [7]],
      [[1], [2], [0, 5, 6], [3], [4], [7]],
      [[1, 2], [0], [5], [6], [3, 4], [7]],
      [[1], [2], [0, 5], [6], [3, 4], [7]],
      [[1], [2], [0], [5, 6], [3, 4], [7]],
      [[1, 2], [0, 5, 6], [3, 4], [7]],
      [[1], [2], [0, 5, 6], [3], [4, 7]],
      [[1, 2], [0, 5], [6], [3, 4, 7]],
      [[1, 2], [0], [5, 6], [3, 4, 7]],
      [[1], [2], [0, 5, 6], [3, 4, 7]],
      [[1, 2], [0, 5, 6], [3, 4, 7]]]) = true) ∧
    (decide (fastSearch 7 9 [5, 1, 6, 0, 2, 3, 4, 7] = out837) = true) ∧
    (decide (fastSearch 7 9 [5, 1, 0, 6, 3, 2, 4, 7] = out838) = true) ∧
    (decide (fastSearch 7 9 [1, 5, 6, 0, 3, 2, 4, 7] = out839) = true) := by decide +kernel

theorem checked835 : fastSearch 7 10 [2, 1, 6, 5, 0, 7, 4, 3] = out835 :=
  of_decide_eq_true checkedBatch835.1

theorem next836 : fastNext 7 [1, 2, 0, 5, 6, 3, 4, 7] = [[[1, 2], [0, 5], [6], [3], [4], [7]], [[1, 2], [0], [5, 6], [3], [4], [7]], [[1], [2], [0, 5, 6], [3], [4], [7]], [[1, 2], [0], [5], [6], [3, 4], [7]], [[1], [2], [0, 5], [6], [3, 4], [7]], [[1], [2], [0], [5, 6], [3, 4], [7]], [[1, 2], [0, 5, 6], [3, 4], [7]], [[1], [2], [0, 5, 6], [3], [4, 7]], [[1, 2], [0, 5], [6], [3, 4, 7]], [[1, 2], [0], [5, 6], [3, 4, 7]], [[1], [2], [0, 5, 6], [3, 4, 7]], [[1, 2], [0, 5, 6], [3, 4, 7]]] :=
  of_decide_eq_true checkedBatch835.2.1

theorem checked837 : fastSearch 7 9 [5, 1, 6, 0, 2, 3, 4, 7] = out837 :=
  of_decide_eq_true checkedBatch835.2.2.1

theorem checked838 : fastSearch 7 9 [5, 1, 0, 6, 3, 2, 4, 7] = out838 :=
  of_decide_eq_true checkedBatch835.2.2.2.1

theorem checked839 : fastSearch 7 9 [1, 5, 6, 0, 3, 2, 4, 7] = out839 :=
  of_decide_eq_true checkedBatch835.2.2.2.2

end MarkedDeterminantCoverage7
