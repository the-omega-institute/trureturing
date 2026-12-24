/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction37
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction37.checked740
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out740 : List Schedule := []

def out741 : List Schedule := []

def out742 : List Schedule := []

def out743 : List Schedule := []

def out744 : List Schedule := []

private theorem checkedBatch740 :
    (decide (fastSearch 3 10 [6, 1, 3, 2, 0, 5, 4, 7] = out740) = true) ∧
    (decide (fastSearch 3 10 [6, 1, 3, 0, 5, 2, 4, 7] = out741) = true) ∧
    (decide (fastSearch 3 10 [1, 6, 3, 5, 2, 0, 4, 7] = out742) = true) ∧
    (decide (fastSearch 3 10 [6, 1, 3, 0, 2, 5, 7, 4] = out743) = true) ∧
    (decide (fastSearch 3 10 [1, 6, 3, 2, 0, 5, 7, 4] = out744) = true) := by decide +kernel

theorem checked740 : fastSearch 3 10 [6, 1, 3, 2, 0, 5, 4, 7] = out740 :=
  of_decide_eq_true checkedBatch740.1

theorem checked741 : fastSearch 3 10 [6, 1, 3, 0, 5, 2, 4, 7] = out741 :=
  of_decide_eq_true checkedBatch740.2.1

theorem checked742 : fastSearch 3 10 [1, 6, 3, 5, 2, 0, 4, 7] = out742 :=
  of_decide_eq_true checkedBatch740.2.2.1

theorem checked743 : fastSearch 3 10 [6, 1, 3, 0, 2, 5, 7, 4] = out743 :=
  of_decide_eq_true checkedBatch740.2.2.2.1

theorem checked744 : fastSearch 3 10 [1, 6, 3, 2, 0, 5, 7, 4] = out744 :=
  of_decide_eq_true checkedBatch740.2.2.2.2

def out745 : List Schedule := []

def out746 : List Schedule := []

def out748 : List Schedule := []

def out749 : List Schedule := []

private theorem checkedBatch745 :
    (decide (fastSearch 3 10 [1, 6, 3, 0, 5, 2, 7, 4] = out745) = true) ∧
    (decide (fastSearch 3 10 [6, 1, 3, 5, 2, 0, 7, 4] = out746) = true) ∧
    (decide (fastNext 3 [1, 6, 3, 0, 2, 5, 4, 7] = [[[1, 6], [3], [0, 2], [5], [4], [7]],
      [[1, 6], [3], [0], [2, 5], [4], [7]],
      [[1], [6], [3], [0, 2, 5], [4], [7]],
      [[1, 6], [3], [0], [2], [5], [4, 7]],
      [[1], [6], [3], [0, 2], [5], [4, 7]],
      [[1], [6], [3], [0], [2, 5], [4, 7]],
      [[1, 6], [3], [0, 2, 5], [4, 7]]]) = true) ∧
    (decide (fastSearch 3 11 [1, 0, 3, 6, 5, 2, 7, 4] = out748) = true) ∧
    (decide (fastSearch 3 11 [1, 6, 3, 0, 5, 2, 7, 4] = out749) = true) := by decide +kernel

theorem checked745 : fastSearch 3 10 [1, 6, 3, 0, 5, 2, 7, 4] = out745 :=
  of_decide_eq_true checkedBatch745.1

theorem checked746 : fastSearch 3 10 [6, 1, 3, 5, 2, 0, 7, 4] = out746 :=
  of_decide_eq_true checkedBatch745.2.1

theorem next747 : fastNext 3 [1, 6, 3, 0, 2, 5, 4, 7] = [[[1, 6], [3], [0, 2], [5], [4], [7]], [[1, 6], [3], [0], [2, 5], [4], [7]], [[1], [6], [3], [0, 2, 5], [4], [7]], [[1, 6], [3], [0], [2], [5], [4, 7]], [[1], [6], [3], [0, 2], [5], [4, 7]], [[1], [6], [3], [0], [2, 5], [4, 7]], [[1, 6], [3], [0, 2, 5], [4, 7]]] :=
  of_decide_eq_true checkedBatch745.2.2.1

theorem checked748 : fastSearch 3 11 [1, 0, 3, 6, 5, 2, 7, 4] = out748 :=
  of_decide_eq_true checkedBatch745.2.2.2.1

theorem checked749 : fastSearch 3 11 [1, 6, 3, 0, 5, 2, 7, 4] = out749 :=
  of_decide_eq_true checkedBatch745.2.2.2.2

def out751 : List Schedule := []

def out752 : List Schedule := [[[[0, 6], [3], [1], [2, 5], [7], [4]], [[6], [0], [3], [1, 5], [2, 7], [4]], [[6], [0], [3], [5], [1, 7], [2, 4]], [[6], [0, 3, 5, 7], [1, 4], [2]], [[6, 7], [5], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

def out753 : List Schedule := []

def out754 : List Schedule := []

private theorem checkedBatch750 :
    (decide (fastNext 3 [1, 0, 3, 6, 2, 5, 4, 7] = [[[1], [0, 3, 6], [2], [5], [4], [7]],
      [[1], [0], [3], [6], [2, 5], [4, 7]],
      [[1], [0, 3, 6], [2, 5], [4, 7]]]) = true) ∧
    (decide (fastSearch 3 12 [1, 0, 3, 2, 6, 5, 7, 4] = out751) = true) ∧
    (decide (fastSearch 3 11 [0, 6, 3, 1, 2, 5, 7, 4] = out752) = true) ∧
    (decide (fastSearch 3 11 [6, 3, 1, 0, 5, 2, 7, 4] = out753) = true) ∧
    (decide (fastSearch 3 11 [1, 0, 3, 6, 2, 7, 5, 4] = out754) = true) := by decide +kernel

theorem next750 : fastNext 3 [1, 0, 3, 6, 2, 5, 4, 7] = [[[1], [0, 3, 6], [2], [5], [4], [7]], [[1], [0], [3], [6], [2, 5], [4, 7]], [[1], [0, 3, 6], [2, 5], [4, 7]]] :=
  of_decide_eq_true checkedBatch750.1

theorem checked751 : fastSearch 3 12 [1, 0, 3, 2, 6, 5, 7, 4] = out751 :=
  of_decide_eq_true checkedBatch750.2.1

theorem checked752 : fastSearch 3 11 [0, 6, 3, 1, 2, 5, 7, 4] = out752 :=
  of_decide_eq_true checkedBatch750.2.2.1

theorem checked753 : fastSearch 3 11 [6, 3, 1, 0, 5, 2, 7, 4] = out753 :=
  of_decide_eq_true checkedBatch750.2.2.2.1

theorem checked754 : fastSearch 3 11 [1, 0, 3, 6, 2, 7, 5, 4] = out754 :=
  of_decide_eq_true checkedBatch750.2.2.2.2

def out755 : List Schedule := []

def out756 : List Schedule := []

def out757 : List Schedule := []

def out758 : List Schedule := []

def out759 : List Schedule := [[[[0, 1, 6], [3, 7], [5], [2], [4]], [[6], [1], [0, 7], [3], [5], [2, 4]], [[6], [1], [7], [0, 3, 5], [4], [2]], [[6], [1, 7], [5], [3], [0, 4], [2]], [[6], [7], [1, 5], [3], [4], [0, 2]], [[6], [7], [5], [1, 3, 4], [2], [0]], [[6, 7], [5], [4], [3], [1, 2], [0]]], [[[0], [1, 6], [3], [7], [5], [2, 4]], [[0], [6], [1, 3, 7], [5], [4], [2]], [[0, 6], [7], [3], [1, 5], [4], [2]], [[6], [0, 7], [3], [5], [1, 4], [2]], [[6], [7], [0, 3, 5], [4], [1], [2]], [[6, 7], [5], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

private theorem checkedBatch755 :
    (decide (fastSearch 3 11 [6, 3, 1, 0, 2, 7, 5, 4] = out755) = true) ∧
    (decide (fastSearch 3 11 [0, 1, 3, 6, 7, 5, 2, 4] = out756) = true) ∧
    (decide (fastSearch 3 11 [0, 3, 1, 6, 7, 5, 2, 4] = out757) = true) ∧
    (decide (fastSearch 3 11 [3, 1, 0, 6, 7, 5, 2, 4] = out758) = true) ∧
    (decide (fastSearch 3 11 [0, 1, 6, 3, 7, 5, 2, 4] = out759) = true) := by decide +kernel

theorem checked755 : fastSearch 3 11 [6, 3, 1, 0, 2, 7, 5, 4] = out755 :=
  of_decide_eq_true checkedBatch755.1

theorem checked756 : fastSearch 3 11 [0, 1, 3, 6, 7, 5, 2, 4] = out756 :=
  of_decide_eq_true checkedBatch755.2.1

theorem checked757 : fastSearch 3 11 [0, 3, 1, 6, 7, 5, 2, 4] = out757 :=
  of_decide_eq_true checkedBatch755.2.2.1

theorem checked758 : fastSearch 3 11 [3, 1, 0, 6, 7, 5, 2, 4] = out758 :=
  of_decide_eq_true checkedBatch755.2.2.2.1

theorem checked759 : fastSearch 3 11 [0, 1, 6, 3, 7, 5, 2, 4] = out759 :=
  of_decide_eq_true checkedBatch755.2.2.2.2

end MarkedDeterminantCoverage3
