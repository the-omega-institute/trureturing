/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction37
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction37.checked740
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out740 : List Schedule := []

def out741 : List Schedule := []

def out742 : List Schedule := []

def out743 : List Schedule := []

def out744 : List Schedule := []

private theorem checkedBatch740 :
    (decide (fastSearch 0 10 [6, 3, 2, 0, 1, 7, 4, 5] = out740) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 3, 6, 7, 4, 1, 5] = out741) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 3, 6, 7, 4, 1, 5] = out742) = true) ∧
    (decide (fastSearch 0 10 [3, 2, 0, 6, 7, 4, 1, 5] = out743) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 3, 2, 7, 4, 1, 5] = out744) = true) := by decide +kernel

theorem checked740 : fastSearch 0 10 [6, 3, 2, 0, 1, 7, 4, 5] = out740 :=
  of_decide_eq_true checkedBatch740.1

theorem checked741 : fastSearch 0 10 [0, 2, 3, 6, 7, 4, 1, 5] = out741 :=
  of_decide_eq_true checkedBatch740.2.1

theorem checked742 : fastSearch 0 10 [2, 0, 3, 6, 7, 4, 1, 5] = out742 :=
  of_decide_eq_true checkedBatch740.2.2.1

theorem checked743 : fastSearch 0 10 [3, 2, 0, 6, 7, 4, 1, 5] = out743 :=
  of_decide_eq_true checkedBatch740.2.2.2.1

theorem checked744 : fastSearch 0 10 [0, 6, 3, 2, 7, 4, 1, 5] = out744 :=
  of_decide_eq_true checkedBatch740.2.2.2.2

def out745 : List Schedule := []

def out747 : List Schedule := []

def out748 : List Schedule := []

def out749 : List Schedule := []

private theorem checkedBatch745 :
    (decide (fastSearch 0 10 [6, 3, 2, 0, 7, 4, 1, 5] = out745) = true) ∧
    (decide (fastNext 0 [0, 2, 3, 6, 1, 4, 7, 5] = [[[0], [2, 3, 6], [1], [4], [7], [5]],
      [[0], [2, 3], [6], [1, 4], [7], [5]],
      [[0], [2], [3, 6], [1, 4], [7], [5]],
      [[0, 2, 3, 6], [1, 4], [7], [5]],
      [[0], [2, 3], [6], [1], [4, 7], [5]],
      [[0], [2], [3, 6], [1], [4, 7], [5]],
      [[0, 2, 3, 6], [1], [4, 7], [5]],
      [[0], [2], [3], [6], [1, 4, 7], [5]],
      [[0, 2], [3], [6], [1, 4, 7], [5]],
      [[0, 2, 3], [6], [1, 4, 7], [5]],
      [[0], [2, 3, 6], [1, 4, 7], [5]],
      [[0, 2, 3, 6], [1, 4, 7], [5]]]) = true) ∧
    (decide (fastSearch 0 11 [3, 2, 0, 6, 1, 4, 7, 5] = out747) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 3, 1, 6, 7, 5, 4] = out748) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 3, 1, 6, 7, 5, 4] = out749) = true) := by decide +kernel

theorem checked745 : fastSearch 0 10 [6, 3, 2, 0, 7, 4, 1, 5] = out745 :=
  of_decide_eq_true checkedBatch745.1

theorem next746 : fastNext 0 [0, 2, 3, 6, 1, 4, 7, 5] = [[[0], [2, 3, 6], [1], [4], [7], [5]], [[0], [2, 3], [6], [1, 4], [7], [5]], [[0], [2], [3, 6], [1, 4], [7], [5]], [[0, 2, 3, 6], [1, 4], [7], [5]], [[0], [2, 3], [6], [1], [4, 7], [5]], [[0], [2], [3, 6], [1], [4, 7], [5]], [[0, 2, 3, 6], [1], [4, 7], [5]], [[0], [2], [3], [6], [1, 4, 7], [5]], [[0, 2], [3], [6], [1, 4, 7], [5]], [[0, 2, 3], [6], [1, 4, 7], [5]], [[0], [2, 3, 6], [1, 4, 7], [5]], [[0, 2, 3, 6], [1, 4, 7], [5]]] :=
  of_decide_eq_true checkedBatch745.2.1

theorem checked747 : fastSearch 0 11 [3, 2, 0, 6, 1, 4, 7, 5] = out747 :=
  of_decide_eq_true checkedBatch745.2.2.1

theorem checked748 : fastSearch 0 11 [0, 2, 3, 1, 6, 7, 5, 4] = out748 :=
  of_decide_eq_true checkedBatch745.2.2.2.1

theorem checked749 : fastSearch 0 11 [2, 0, 3, 1, 6, 7, 5, 4] = out749 :=
  of_decide_eq_true checkedBatch745.2.2.2.2

def out750 : List Schedule := []

def out751 : List Schedule := []

def out752 : List Schedule := []

def out754 : List Schedule := []

private theorem checkedBatch750 :
    (decide (fastSearch 0 11 [3, 2, 0, 1, 6, 7, 5, 4] = out750) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 2, 6, 1, 7, 5, 4] = out751) = true) ∧
    (decide (fastSearch 0 11 [3, 2, 0, 6, 1, 7, 5, 4] = out752) = true) ∧
    (decide (fastNext 0 [0, 2, 3, 1, 6, 4, 5, 7] = [[[0], [2, 3], [1, 6], [4], [5], [7]],
      [[0], [2, 3], [1], [6], [4, 5], [7]],
      [[0], [2], [3], [1, 6], [4, 5], [7]],
      [[0, 2, 3], [1, 6], [4, 5], [7]],
      [[0], [2, 3], [1], [6], [4], [5, 7]],
      [[0], [2], [3], [1, 6], [4], [5, 7]],
      [[0, 2, 3], [1, 6], [4], [5, 7]],
      [[0], [2], [3], [1], [6], [4, 5, 7]],
      [[0, 2], [3], [1], [6], [4, 5, 7]],
      [[0, 2, 3], [1], [6], [4, 5, 7]],
      [[0], [2, 3], [1, 6], [4, 5, 7]],
      [[0, 2, 3], [1, 6], [4, 5, 7]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 2, 4, 1, 5, 3, 7] = out754) = true) := by decide +kernel

theorem checked750 : fastSearch 0 11 [3, 2, 0, 1, 6, 7, 5, 4] = out750 :=
  of_decide_eq_true checkedBatch750.1

theorem checked751 : fastSearch 0 11 [0, 3, 2, 6, 1, 7, 5, 4] = out751 :=
  of_decide_eq_true checkedBatch750.2.1

theorem checked752 : fastSearch 0 11 [3, 2, 0, 6, 1, 7, 5, 4] = out752 :=
  of_decide_eq_true checkedBatch750.2.2.1

theorem next753 : fastNext 0 [0, 2, 3, 1, 6, 4, 5, 7] = [[[0], [2, 3], [1, 6], [4], [5], [7]], [[0], [2, 3], [1], [6], [4, 5], [7]], [[0], [2], [3], [1, 6], [4, 5], [7]], [[0, 2, 3], [1, 6], [4, 5], [7]], [[0], [2, 3], [1], [6], [4], [5, 7]], [[0], [2], [3], [1, 6], [4], [5, 7]], [[0, 2, 3], [1, 6], [4], [5, 7]], [[0], [2], [3], [1], [6], [4, 5, 7]], [[0, 2], [3], [1], [6], [4, 5, 7]], [[0, 2, 3], [1], [6], [4, 5, 7]], [[0], [2, 3], [1, 6], [4, 5, 7]], [[0, 2, 3], [1, 6], [4, 5, 7]]] :=
  of_decide_eq_true checkedBatch750.2.2.2.1

theorem checked754 : fastSearch 0 10 [0, 6, 2, 4, 1, 5, 3, 7] = out754 :=
  of_decide_eq_true checkedBatch750.2.2.2.2

def out755 : List Schedule := []

def out756 : List Schedule := []

def out757 : List Schedule := []

def out758 : List Schedule := []

def out759 : List Schedule := []

private theorem checkedBatch755 :
    (decide (fastSearch 0 10 [0, 6, 2, 1, 5, 4, 3, 7] = out755) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 6, 5, 4, 1, 3, 7] = out756) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 6, 5, 4, 1, 3, 7] = out757) = true) ∧
    (decide (fastSearch 0 10 [6, 2, 0, 5, 4, 1, 3, 7] = out758) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 2, 1, 4, 5, 7, 3] = out759) = true) := by decide +kernel

theorem checked755 : fastSearch 0 10 [0, 6, 2, 1, 5, 4, 3, 7] = out755 :=
  of_decide_eq_true checkedBatch755.1

theorem checked756 : fastSearch 0 10 [0, 2, 6, 5, 4, 1, 3, 7] = out756 :=
  of_decide_eq_true checkedBatch755.2.1

theorem checked757 : fastSearch 0 10 [2, 0, 6, 5, 4, 1, 3, 7] = out757 :=
  of_decide_eq_true checkedBatch755.2.2.1

theorem checked758 : fastSearch 0 10 [6, 2, 0, 5, 4, 1, 3, 7] = out758 :=
  of_decide_eq_true checkedBatch755.2.2.2.1

theorem checked759 : fastSearch 0 10 [0, 6, 2, 1, 4, 5, 7, 3] = out759 :=
  of_decide_eq_true checkedBatch755.2.2.2.2

end MarkedDeterminantCoverage0
