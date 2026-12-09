/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction37
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction37.checked740
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out740 : List Schedule := [[[[6], [0], [3], [1, 4, 7], [2], [5]], [[6], [0], [3, 7], [4], [1], [2, 5]], [[6], [0, 7], [3], [4], [1, 5], [2]], [[6, 7], [0, 3, 4, 5], [1], [2]], [[7], [6], [5], [4], [3], [0, 1, 2]]]]

def out741 : List Schedule := []

def out742 : List Schedule := []

def out743 : List Schedule := []

def out744 : List Schedule := []

private theorem checkedBatch740 :
    (decide (fastSearch 4 9 [6, 0, 3, 1, 4, 7, 2, 5] = out740) = true) ∧
    (decide (fastSearch 4 9 [0, 6, 1, 7, 4, 3, 2, 5] = out741) = true) ∧
    (decide (fastSearch 4 9 [6, 0, 7, 4, 3, 1, 2, 5] = out742) = true) ∧
    (decide (fastSearch 4 9 [6, 0, 1, 3, 4, 7, 5, 2] = out743) = true) ∧
    (decide (fastSearch 4 9 [6, 0, 4, 3, 1, 7, 5, 2] = out744) = true) := by decide +kernel

theorem checked740 : fastSearch 4 9 [6, 0, 3, 1, 4, 7, 2, 5] = out740 :=
  of_decide_eq_true checkedBatch740.1

theorem checked741 : fastSearch 4 9 [0, 6, 1, 7, 4, 3, 2, 5] = out741 :=
  of_decide_eq_true checkedBatch740.2.1

theorem checked742 : fastSearch 4 9 [6, 0, 7, 4, 3, 1, 2, 5] = out742 :=
  of_decide_eq_true checkedBatch740.2.2.1

theorem checked743 : fastSearch 4 9 [6, 0, 1, 3, 4, 7, 5, 2] = out743 :=
  of_decide_eq_true checkedBatch740.2.2.2.1

theorem checked744 : fastSearch 4 9 [6, 0, 4, 3, 1, 7, 5, 2] = out744 :=
  of_decide_eq_true checkedBatch740.2.2.2.2

def out745 : List Schedule := []

def out746 : List Schedule := []

def out747 : List Schedule := [[[[0, 6], [7], [4], [3], [1, 5], [2]], [[6], [0, 7], [4], [3, 5], [1], [2]], [[6], [7], [0, 4, 5], [3], [1], [2]], [[6, 7], [5], [4], [0, 3], [1], [2]], [[7], [6], [5], [4], [3], [0, 1, 2]]]]

def out748 : List Schedule := []

private theorem checkedBatch745 :
    (decide (fastSearch 4 9 [6, 0, 3, 1, 7, 4, 5, 2] = out745) = true) ∧
    (decide (fastSearch 4 9 [6, 0, 1, 7, 4, 3, 5, 2] = out746) = true) ∧
    (decide (fastSearch 4 9 [0, 6, 7, 4, 3, 1, 5, 2] = out747) = true) ∧
    (decide (fastSearch 4 9 [6, 0, 7, 4, 3, 1, 5, 2] = out748) = true) ∧
    (decide (fastNext 4 [0, 6, 1, 3, 4, 7, 2, 5] = [[[0, 6], [1, 3], [4], [7], [2], [5]],
      [[0], [6], [1], [3, 4, 7], [2], [5]],
      [[0, 6], [1, 3, 4, 7], [2], [5]],
      [[0, 6], [1], [3], [4], [7], [2, 5]],
      [[0], [6], [1, 3], [4], [7], [2, 5]],
      [[0, 6], [1, 3, 4], [7], [2, 5]],
      [[0, 6], [1, 3], [4, 7], [2, 5]],
      [[0, 6], [1], [3, 4, 7], [2, 5]],
      [[0], [6], [1, 3, 4, 7], [2, 5]],
      [[0, 6], [1, 3, 4, 7], [2, 5]]]) = true) := by decide +kernel

theorem checked745 : fastSearch 4 9 [6, 0, 3, 1, 7, 4, 5, 2] = out745 :=
  of_decide_eq_true checkedBatch745.1

theorem checked746 : fastSearch 4 9 [6, 0, 1, 7, 4, 3, 5, 2] = out746 :=
  of_decide_eq_true checkedBatch745.2.1

theorem checked747 : fastSearch 4 9 [0, 6, 7, 4, 3, 1, 5, 2] = out747 :=
  of_decide_eq_true checkedBatch745.2.2.1

theorem checked748 : fastSearch 4 9 [6, 0, 7, 4, 3, 1, 5, 2] = out748 :=
  of_decide_eq_true checkedBatch745.2.2.2.1

theorem next749 : fastNext 4 [0, 6, 1, 3, 4, 7, 2, 5] = [[[0, 6], [1, 3], [4], [7], [2], [5]], [[0], [6], [1], [3, 4, 7], [2], [5]], [[0, 6], [1, 3, 4, 7], [2], [5]], [[0, 6], [1], [3], [4], [7], [2, 5]], [[0], [6], [1, 3], [4], [7], [2, 5]], [[0, 6], [1, 3, 4], [7], [2, 5]], [[0, 6], [1, 3], [4, 7], [2, 5]], [[0, 6], [1], [3, 4, 7], [2, 5]], [[0], [6], [1, 3, 4, 7], [2, 5]], [[0, 6], [1, 3, 4, 7], [2, 5]]] :=
  of_decide_eq_true checkedBatch745.2.2.2.2

def out751 : List Schedule := [[[[0], [1, 3, 6], [4], [7], [5], [2]], [[0], [6], [3], [1, 4, 7], [5], [2]], [[0, 6], [3, 7], [4], [1], [5], [2]], [[6], [0, 7], [3], [4], [1, 5], [2]], [[6, 7], [0, 3, 4, 5], [1], [2]], [[7], [6], [5], [4], [3], [0, 1, 2]]], [[[0], [1, 3, 6], [4], [7], [5], [2]], [[0], [6], [3], [1, 4, 7], [5], [2]], [[0, 6], [3], [7], [4], [1, 5], [2]], [[6], [0, 3, 7], [4], [5], [1], [2]], [[6], [7], [3], [0, 4, 5], [1], [2]], [[6, 7], [3, 5], [4], [0], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

def out752 : List Schedule := []

def out753 : List Schedule := []

def out754 : List Schedule := [[[[0], [6], [3], [1, 4, 7], [5], [2]], [[0, 6], [3, 7], [4], [1], [5], [2]], [[6], [0, 7], [3], [4], [1, 5], [2]], [[6, 7], [0, 3, 4, 5], [1], [2]], [[7], [6], [5], [4], [3], [0, 1, 2]]], [[[0], [6], [3], [1, 4, 7], [5], [2]], [[0, 6], [3], [7], [4], [1, 5], [2]], [[6], [0, 3, 7], [4], [5], [1], [2]], [[6], [7], [3], [0, 4, 5], [1], [2]], [[6, 7], [3, 5], [4], [0], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

private theorem checkedBatch750 :
    (decide (fastNext 4 [0, 1, 6, 3, 4, 2, 7, 5] = [[[0, 1, 6], [3], [4], [2], [7], [5]],
      [[0, 1, 6], [3, 4], [2], [7], [5]],
      [[0, 1], [6], [3], [4], [2, 7], [5]],
      [[0], [1, 6], [3], [4], [2, 7], [5]]]) = true) ∧
    (decide (fastSearch 4 11 [0, 1, 3, 6, 4, 7, 5, 2] = out751) = true) ∧
    (decide (fastSearch 4 11 [3, 1, 0, 6, 4, 7, 5, 2] = out752) = true) ∧
    (decide (fastSearch 4 11 [1, 0, 6, 3, 4, 7, 5, 2] = out753) = true) ∧
    (decide (fastSearch 4 11 [0, 6, 3, 1, 4, 7, 5, 2] = out754) = true) := by decide +kernel

theorem next750 : fastNext 4 [0, 1, 6, 3, 4, 2, 7, 5] = [[[0, 1, 6], [3], [4], [2], [7], [5]], [[0, 1, 6], [3, 4], [2], [7], [5]], [[0, 1], [6], [3], [4], [2, 7], [5]], [[0], [1, 6], [3], [4], [2, 7], [5]]] :=
  of_decide_eq_true checkedBatch750.1

theorem checked751 : fastSearch 4 11 [0, 1, 3, 6, 4, 7, 5, 2] = out751 :=
  of_decide_eq_true checkedBatch750.2.1

theorem checked752 : fastSearch 4 11 [3, 1, 0, 6, 4, 7, 5, 2] = out752 :=
  of_decide_eq_true checkedBatch750.2.2.1

theorem checked753 : fastSearch 4 11 [1, 0, 6, 3, 4, 7, 5, 2] = out753 :=
  of_decide_eq_true checkedBatch750.2.2.2.1

theorem checked754 : fastSearch 4 11 [0, 6, 3, 1, 4, 7, 5, 2] = out754 :=
  of_decide_eq_true checkedBatch750.2.2.2.2

def out755 : List Schedule := []

def out757 : List Schedule := [[[[3], [1], [0, 6], [4], [2], [5, 7]], [[3], [1, 6], [0], [4], [2, 7], [5]], [[3], [6], [1], [0, 4, 7], [2], [5]], [[3, 6], [1, 7], [4], [0], [2], [5]], [[6], [3], [7], [1, 4], [0, 2, 5]], [[6], [3, 7], [4], [1, 5], [2], [0]], [[6], [7], [3, 4, 5], [1], [2], [0]], [[6, 7], [5], [4], [3], [1, 2], [0]]], [[[3], [1], [0, 6], [4], [2], [5, 7]], [[3], [1, 6], [0], [4], [2, 7], [5]], [[3], [6], [1], [0, 4, 7], [2], [5]], [[3, 6], [1, 7], [4], [0], [2], [5]], [[6], [3], [7], [1, 4], [0, 2, 5]], [[6], [3, 7], [4], [1, 5], [2], [0]], [[6, 7], [3], [4], [5], [1, 2], [0]], [[7], [6], [3, 4, 5], [2], [1], [0]]], [[[3], [1], [0, 6], [4], [2], [5, 7]], [[3], [1, 6], [0], [4], [2, 7], [5]], [[3], [6], [1], [0, 4, 7], [2], [5]], [[3, 6], [1, 7], [4], [0], [2], [5]], [[6], [3], [7], [1, 4], [0, 2, 5]], [[6], [3, 7], [4], [1, 5], [2], [0]], [[6, 7], [3, 4, 5], [1, 2], [0]]]]

def out758 : List Schedule := []

def out759 : List Schedule := [[[[3], [0, 6], [4], [2], [1, 7], [5]], [[3, 6], [0], [4], [2, 7], [1], [5]], [[6], [3], [0, 4, 7], [2], [1], [5]], [[6], [3, 7], [4], [0, 2], [1], [5]], [[6], [7], [3], [4], [2], [0, 1, 5]], [[6, 7], [3], [4], [2, 5], [1], [0]], [[7], [6], [3, 4, 5], [2], [1], [0]]], [[[3], [0, 6], [4], [2], [1, 7], [5]], [[3, 6], [0], [4], [2, 7], [1], [5]], [[6], [3], [0, 4, 7], [2], [1], [5]], [[6], [3, 7], [4], [0], [2], [1, 5]], [[6], [7], [3], [4], [0, 2, 5], [1]], [[6], [7], [3, 4, 5], [2], [0], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]], [[[3], [0, 6], [4], [2], [1, 7], [5]], [[3, 6], [0], [4], [2, 7], [1], [5]], [[6], [3], [0, 4, 7], [2], [1], [5]], [[6], [3, 7], [4], [0], [2], [1, 5]], [[6], [7], [3], [4], [0, 2, 5], [1]], [[6, 7], [3], [4], [5], [2], [0, 1]], [[7], [6], [3, 4, 5], [2], [1], [0]]], [[[3], [0, 6], [4], [2], [1, 7], [5]], [[3, 6], [0], [4], [2, 7], [1], [5]], [[6], [3], [0, 4, 7], [2], [1], [5]], [[6], [3, 7], [4], [0], [2], [1, 5]], [[6], [7], [3], [4], [0, 2, 5], [1]], [[6, 7], [3, 4, 5], [2], [0, 1]]]]

private theorem checkedBatch755 :
    (decide (fastSearch 4 11 [6, 3, 1, 0, 4, 7, 5, 2] = out755) = true) ∧
    (decide (fastNext 4 [0, 1, 3, 6, 4, 2, 5, 7] = [[[0, 1, 3], [6], [4], [2], [5], [7]],
      [[0, 1], [3, 6], [4], [2], [5], [7]],
      [[0], [1, 3, 6], [4], [2], [5], [7]],
      [[0, 1], [3], [6], [4], [2, 5], [7]],
      [[0], [1, 3], [6], [4], [2, 5], [7]],
      [[0], [1], [3, 6], [4], [2, 5], [7]],
      [[0, 1], [3], [6], [4], [2], [5, 7]],
      [[0], [1, 3], [6], [4], [2], [5, 7]],
      [[0], [1], [3, 6], [4], [2], [5, 7]],
      [[0], [1], [3], [6], [4], [2, 5, 7]],
      [[0, 1, 3], [6], [4], [2, 5, 7]],
      [[0, 1], [3, 6], [4], [2, 5, 7]],
      [[0], [1, 3, 6], [4], [2, 5, 7]],
      [[0, 1, 3, 6], [4], [2, 5, 7]]]) = true) ∧
    (decide (fastSearch 4 12 [3, 1, 0, 6, 4, 2, 5, 7] = out757) = true) ∧
    (decide (fastSearch 4 11 [3, 0, 2, 1, 4, 6, 7, 5] = out758) = true) ∧
    (decide (fastSearch 4 11 [3, 0, 6, 4, 2, 1, 7, 5] = out759) = true) := by decide +kernel

theorem checked755 : fastSearch 4 11 [6, 3, 1, 0, 4, 7, 5, 2] = out755 :=
  of_decide_eq_true checkedBatch755.1

theorem next756 : fastNext 4 [0, 1, 3, 6, 4, 2, 5, 7] = [[[0, 1, 3], [6], [4], [2], [5], [7]], [[0, 1], [3, 6], [4], [2], [5], [7]], [[0], [1, 3, 6], [4], [2], [5], [7]], [[0, 1], [3], [6], [4], [2, 5], [7]], [[0], [1, 3], [6], [4], [2, 5], [7]], [[0], [1], [3, 6], [4], [2, 5], [7]], [[0, 1], [3], [6], [4], [2], [5, 7]], [[0], [1, 3], [6], [4], [2], [5, 7]], [[0], [1], [3, 6], [4], [2], [5, 7]], [[0], [1], [3], [6], [4], [2, 5, 7]], [[0, 1, 3], [6], [4], [2, 5, 7]], [[0, 1], [3, 6], [4], [2, 5, 7]], [[0], [1, 3, 6], [4], [2, 5, 7]], [[0, 1, 3, 6], [4], [2, 5, 7]]] :=
  of_decide_eq_true checkedBatch755.2.1

theorem checked757 : fastSearch 4 12 [3, 1, 0, 6, 4, 2, 5, 7] = out757 :=
  of_decide_eq_true checkedBatch755.2.2.1

theorem checked758 : fastSearch 4 11 [3, 0, 2, 1, 4, 6, 7, 5] = out758 :=
  of_decide_eq_true checkedBatch755.2.2.2.1

theorem checked759 : fastSearch 4 11 [3, 0, 6, 4, 2, 1, 7, 5] = out759 :=
  of_decide_eq_true checkedBatch755.2.2.2.2

end MarkedDeterminantCoverage4
