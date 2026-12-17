/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction41
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction41.checked820
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out820 : List Schedule := [[[[2, 4], [5], [3], [0, 7], [1], [6]], [[4], [2], [5], [3, 7], [0, 1, 6]], [[4], [2, 5, 7], [3, 6], [1], [0]], [[4, 7], [5], [2, 6], [3], [1], [0]], [[7], [4, 5, 6], [2, 3], [1], [0]]]]

def out821 : List Schedule := [[[[4], [2], [0, 3, 7], [5], [1], [6]], [[4], [2, 7], [3], [0, 5], [1], [6]], [[4], [7], [2], [3, 5], [0, 1, 6]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

def out822 : List Schedule := [[[[4], [2, 7], [5], [3], [0, 1], [6]], [[4, 7], [2], [5], [3], [1], [0, 6]], [[7], [4], [2, 5], [3], [1, 6], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[4], [2, 7], [5], [3], [0, 1], [6]], [[4], [7], [2, 5], [3], [1], [0, 6]], [[4, 7], [5], [2], [3], [1, 6], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[4], [2, 7], [5], [3], [0], [1, 6]], [[4, 7], [2], [5], [3], [0, 6], [1]], [[7], [4], [2, 5], [3], [6], [0, 1]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[4], [2, 7], [5], [3], [0], [1, 6]], [[4], [7], [2, 5], [3], [0, 6], [1]], [[4], [7], [5], [2, 3, 6], [0], [1]], [[4, 7], [5], [6], [3], [2], [0, 1]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[4], [2, 7], [5], [3], [0], [1, 6]], [[4], [7], [2, 5], [3], [0, 6], [1]], [[4, 7], [5], [2], [3], [6], [0, 1]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[4], [2, 7], [5], [3], [0], [1, 6]], [[4], [7], [2, 5], [3], [0, 6], [1]], [[4, 7], [5], [2, 3, 6], [0, 1]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

def out823 : List Schedule := []

def out824 : List Schedule := []

private theorem checkedBatch820 :
    (decide (fastSearch 3 9 [2, 4, 5, 3, 0, 7, 1, 6] = out820) = true) ∧
    (decide (fastSearch 3 9 [4, 2, 0, 3, 7, 5, 1, 6] = out821) = true) ∧
    (decide (fastSearch 3 9 [4, 2, 7, 5, 3, 0, 1, 6] = out822) = true) ∧
    (decide (fastSearch 3 9 [4, 2, 0, 3, 5, 7, 6, 1] = out823) = true) ∧
    (decide (fastSearch 3 9 [4, 2, 5, 3, 0, 7, 6, 1] = out824) = true) := by decide +kernel

theorem checked820 : fastSearch 3 9 [2, 4, 5, 3, 0, 7, 1, 6] = out820 :=
  of_decide_eq_true checkedBatch820.1

theorem checked821 : fastSearch 3 9 [4, 2, 0, 3, 7, 5, 1, 6] = out821 :=
  of_decide_eq_true checkedBatch820.2.1

theorem checked822 : fastSearch 3 9 [4, 2, 7, 5, 3, 0, 1, 6] = out822 :=
  of_decide_eq_true checkedBatch820.2.2.1

theorem checked823 : fastSearch 3 9 [4, 2, 0, 3, 5, 7, 6, 1] = out823 :=
  of_decide_eq_true checkedBatch820.2.2.2.1

theorem checked824 : fastSearch 3 9 [4, 2, 5, 3, 0, 7, 6, 1] = out824 :=
  of_decide_eq_true checkedBatch820.2.2.2.2

def out825 : List Schedule := []

def out826 : List Schedule := []

def out827 : List Schedule := []

def out828 : List Schedule := [[[[2, 4], [7], [5], [3], [0, 6], [1]], [[4], [2, 7], [5], [3], [6], [0, 1]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

def out829 : List Schedule := []

private theorem checkedBatch825 :
    (decide (fastSearch 3 9 [2, 4, 0, 3, 7, 5, 6, 1] = out825) = true) ∧
    (decide (fastSearch 3 9 [4, 2, 3, 0, 7, 5, 6, 1] = out826) = true) ∧
    (decide (fastSearch 3 9 [4, 2, 0, 7, 5, 3, 6, 1] = out827) = true) ∧
    (decide (fastSearch 3 9 [2, 4, 7, 5, 3, 0, 6, 1] = out828) = true) ∧
    (decide (fastSearch 3 9 [4, 2, 7, 5, 3, 0, 6, 1] = out829) = true) := by decide +kernel

theorem checked825 : fastSearch 3 9 [2, 4, 0, 3, 7, 5, 6, 1] = out825 :=
  of_decide_eq_true checkedBatch825.1

theorem checked826 : fastSearch 3 9 [4, 2, 3, 0, 7, 5, 6, 1] = out826 :=
  of_decide_eq_true checkedBatch825.2.1

theorem checked827 : fastSearch 3 9 [4, 2, 0, 7, 5, 3, 6, 1] = out827 :=
  of_decide_eq_true checkedBatch825.2.2.1

theorem checked828 : fastSearch 3 9 [2, 4, 7, 5, 3, 0, 6, 1] = out828 :=
  of_decide_eq_true checkedBatch825.2.2.2.1

theorem checked829 : fastSearch 3 9 [4, 2, 7, 5, 3, 0, 6, 1] = out829 :=
  of_decide_eq_true checkedBatch825.2.2.2.2

def out832 : List Schedule := [[[[4], [0, 2], [3], [5, 7], [1], [6]], [[4], [2], [0, 3, 7], [5], [1], [6]], [[4], [2, 7], [3], [0, 5], [1], [6]], [[4], [7], [2], [3, 5], [0, 1, 6]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

def out833 : List Schedule := []

private theorem checkedBatch830 :
    (decide (fastNext 3 [2, 4, 0, 3, 5, 7, 1, 6] = [[[2], [4], [0, 3, 5], [7], [1], [6]],
      [[2, 4], [0], [3], [5, 7], [1], [6]],
      [[2, 4], [0, 3, 5, 7], [1], [6]],
      [[2, 4], [0], [3], [5], [7], [1, 6]],
      [[2, 4], [0, 3, 5], [7], [1, 6]],
      [[2], [4], [0], [3], [5, 7], [1, 6]],
      [[2, 4], [0, 3], [5, 7], [1, 6]],
      [[2, 4], [0], [3, 5, 7], [1, 6]],
      [[2], [4], [0, 3, 5, 7], [1, 6]],
      [[2, 4], [0, 3, 5, 7], [1, 6]]]) = true) ∧
    (decide (fastNext 3 [2, 0, 4, 3, 5, 1, 7, 6] = [[[2], [0, 4], [3], [5], [1, 7], [6]]]) = true) ∧
    (decide (fastSearch 3 10 [4, 0, 2, 3, 5, 7, 1, 6] = out832) = true) ∧
    (decide (fastSearch 3 10 [4, 0, 5, 3, 2, 7, 1, 6] = out833) = true) ∧
    (decide (fastNext 3 [0, 4, 2, 3, 5, 1, 7, 6] = [[[0], [4], [2, 3, 5], [1], [7], [6]],
      [[0, 4], [2], [3], [5], [1, 7], [6]],
      [[0, 4], [2, 3, 5], [1, 7], [6]]]) = true) := by decide +kernel

theorem next830 : fastNext 3 [2, 4, 0, 3, 5, 7, 1, 6] = [[[2], [4], [0, 3, 5], [7], [1], [6]], [[2, 4], [0], [3], [5, 7], [1], [6]], [[2, 4], [0, 3, 5, 7], [1], [6]], [[2, 4], [0], [3], [5], [7], [1, 6]], [[2, 4], [0, 3, 5], [7], [1, 6]], [[2], [4], [0], [3], [5, 7], [1, 6]], [[2, 4], [0, 3], [5, 7], [1, 6]], [[2, 4], [0], [3, 5, 7], [1, 6]], [[2], [4], [0, 3, 5, 7], [1, 6]], [[2, 4], [0, 3, 5, 7], [1, 6]]] :=
  of_decide_eq_true checkedBatch830.1

theorem next831 : fastNext 3 [2, 0, 4, 3, 5, 1, 7, 6] = [[[2], [0, 4], [3], [5], [1, 7], [6]]] :=
  of_decide_eq_true checkedBatch830.2.1

theorem checked832 : fastSearch 3 10 [4, 0, 2, 3, 5, 7, 1, 6] = out832 :=
  of_decide_eq_true checkedBatch830.2.2.1

theorem checked833 : fastSearch 3 10 [4, 0, 5, 3, 2, 7, 1, 6] = out833 :=
  of_decide_eq_true checkedBatch830.2.2.2.1

theorem next834 : fastNext 3 [0, 4, 2, 3, 5, 1, 7, 6] = [[[0], [4], [2, 3, 5], [1], [7], [6]], [[0, 4], [2], [3], [5], [1, 7], [6]], [[0, 4], [2, 3, 5], [1, 7], [6]]] :=
  of_decide_eq_true checkedBatch830.2.2.2.2

def out835 : List Schedule := [[[[2, 4], [7], [3], [0], [1, 5], [6]], [[4], [2, 7], [3], [0, 5], [1], [6]], [[4], [7], [2], [3, 5], [0, 1, 6]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

def out836 : List Schedule := [[[[4], [2, 7], [3], [0, 5], [1], [6]], [[4], [7], [2], [3, 5], [0, 1, 6]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

def out837 : List Schedule := []

def out838 : List Schedule := []

def out839 : List Schedule := []

private theorem checkedBatch835 :
    (decide (fastSearch 3 9 [2, 4, 7, 3, 0, 1, 5, 6] = out835) = true) ∧
    (decide (fastSearch 3 9 [4, 2, 7, 3, 0, 5, 1, 6] = out836) = true) ∧
    (decide (fastSearch 3 9 [4, 2, 0, 3, 7, 1, 6, 5] = out837) = true) ∧
    (decide (fastSearch 3 9 [4, 2, 7, 3, 0, 1, 6, 5] = out838) = true) ∧
    (decide (fastSearch 3 9 [2, 4, 0, 3, 7, 6, 5, 1] = out839) = true) := by decide +kernel

theorem checked835 : fastSearch 3 9 [2, 4, 7, 3, 0, 1, 5, 6] = out835 :=
  of_decide_eq_true checkedBatch835.1

theorem checked836 : fastSearch 3 9 [4, 2, 7, 3, 0, 5, 1, 6] = out836 :=
  of_decide_eq_true checkedBatch835.2.1

theorem checked837 : fastSearch 3 9 [4, 2, 0, 3, 7, 1, 6, 5] = out837 :=
  of_decide_eq_true checkedBatch835.2.2.1

theorem checked838 : fastSearch 3 9 [4, 2, 7, 3, 0, 1, 6, 5] = out838 :=
  of_decide_eq_true checkedBatch835.2.2.2.1

theorem checked839 : fastSearch 3 9 [2, 4, 0, 3, 7, 6, 5, 1] = out839 :=
  of_decide_eq_true checkedBatch835.2.2.2.2

end MarkedDeterminantCoverage3
