/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction37
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction37.next740
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out741 : List Schedule := []

def out743 : List Schedule := []

def out744 : List Schedule := []

private theorem checkedBatch740 :
    (decide (fastNext 7 [1, 3, 2, 5, 0, 6, 4, 7] = [[[1, 3], [2, 5], [0], [6], [4], [7]],
      [[1, 3], [2], [5], [0, 6], [4], [7]],
      [[1], [3], [2, 5], [0, 6], [4], [7]],
      [[1, 3], [2, 5], [0, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 2, 5, 0, 7, 6, 4] = out741) = true) ∧
    (decide (fastNext 7 [1, 3, 2, 0, 5, 4, 6, 7] = [[[1, 3], [2], [0, 5], [4], [6], [7]],
      [[1, 3], [2], [0], [5], [4, 6], [7]],
      [[1], [3], [2], [0, 5], [4, 6], [7]],
      [[1, 3], [2], [0, 5], [4, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [2, 5, 1, 3, 0, 4, 6, 7] = out743) = true) ∧
    (decide (fastSearch 7 10 [2, 5, 1, 0, 4, 3, 6, 7] = out744) = true) := by decide +kernel

theorem next740 : fastNext 7 [1, 3, 2, 5, 0, 6, 4, 7] = [[[1, 3], [2, 5], [0], [6], [4], [7]], [[1, 3], [2], [5], [0, 6], [4], [7]], [[1], [3], [2, 5], [0, 6], [4], [7]], [[1, 3], [2, 5], [0, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch740.1

theorem checked741 : fastSearch 7 11 [3, 1, 2, 5, 0, 7, 6, 4] = out741 :=
  of_decide_eq_true checkedBatch740.2.1

theorem next742 : fastNext 7 [1, 3, 2, 0, 5, 4, 6, 7] = [[[1, 3], [2], [0, 5], [4], [6], [7]], [[1, 3], [2], [0], [5], [4, 6], [7]], [[1], [3], [2], [0, 5], [4, 6], [7]], [[1, 3], [2], [0, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch740.2.2.1

theorem checked743 : fastSearch 7 10 [2, 5, 1, 3, 0, 4, 6, 7] = out743 :=
  of_decide_eq_true checkedBatch740.2.2.2.1

theorem checked744 : fastSearch 7 10 [2, 5, 1, 0, 4, 3, 6, 7] = out744 :=
  of_decide_eq_true checkedBatch740.2.2.2.2

def out745 : List Schedule := []

def out746 : List Schedule := []

def out747 : List Schedule := []

def out748 : List Schedule := []

def out749 : List Schedule := []

private theorem checkedBatch745 :
    (decide (fastSearch 7 10 [2, 5, 1, 0, 3, 6, 4, 7] = out745) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 5, 3, 0, 6, 4, 7] = out746) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 5, 0, 6, 4, 3, 7] = out747) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 5, 4, 3, 0, 7, 6] = out748) = true) ∧
    (decide (fastSearch 7 10 [2, 5, 1, 3, 0, 7, 6, 4] = out749) = true) := by decide +kernel

theorem checked745 : fastSearch 7 10 [2, 5, 1, 0, 3, 6, 4, 7] = out745 :=
  of_decide_eq_true checkedBatch745.1

theorem checked746 : fastSearch 7 10 [2, 1, 5, 3, 0, 6, 4, 7] = out746 :=
  of_decide_eq_true checkedBatch745.2.1

theorem checked747 : fastSearch 7 10 [2, 1, 5, 0, 6, 4, 3, 7] = out747 :=
  of_decide_eq_true checkedBatch745.2.2.1

theorem checked748 : fastSearch 7 10 [2, 1, 5, 4, 3, 0, 7, 6] = out748 :=
  of_decide_eq_true checkedBatch745.2.2.2.1

theorem checked749 : fastSearch 7 10 [2, 5, 1, 3, 0, 7, 6, 4] = out749 :=
  of_decide_eq_true checkedBatch745.2.2.2.2

def out750 : List Schedule := []

def out751 : List Schedule := []

def out752 : List Schedule := []

def out754 : List Schedule := []

private theorem checkedBatch750 :
    (decide (fastSearch 7 10 [2, 5, 1, 0, 7, 6, 4, 3] = out750) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 5, 7, 6, 4, 3, 0] = out751) = true) ∧
    (decide (fastSearch 7 10 [2, 5, 1, 7, 6, 4, 3, 0] = out752) = true) ∧
    (decide (fastNext 7 [2, 1, 5, 0, 3, 4, 6, 7] = [[[2], [1, 5], [0, 3], [4], [6], [7]],
      [[2], [1, 5], [0], [3, 4], [6], [7]],
      [[2], [1], [5], [0, 3, 4], [6], [7]],
      [[2], [1, 5], [0], [3], [4, 6], [7]],
      [[2], [1], [5], [0, 3], [4, 6], [7]],
      [[2], [1], [5], [0], [3, 4, 6], [7]],
      [[2], [1], [5], [0, 3, 4], [6, 7]],
      [[2], [1, 5], [0, 3], [4, 6, 7]],
      [[2], [1, 5], [0], [3, 4, 6, 7]],
      [[2], [1], [5], [0, 3, 4, 6, 7]],
      [[2], [1, 5], [0, 3, 4, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [5, 2, 1, 0, 4, 3, 6, 7] = out754) = true) := by decide +kernel

theorem checked750 : fastSearch 7 10 [2, 5, 1, 0, 7, 6, 4, 3] = out750 :=
  of_decide_eq_true checkedBatch750.1

theorem checked751 : fastSearch 7 10 [2, 1, 5, 7, 6, 4, 3, 0] = out751 :=
  of_decide_eq_true checkedBatch750.2.1

theorem checked752 : fastSearch 7 10 [2, 5, 1, 7, 6, 4, 3, 0] = out752 :=
  of_decide_eq_true checkedBatch750.2.2.1

theorem next753 : fastNext 7 [2, 1, 5, 0, 3, 4, 6, 7] = [[[2], [1, 5], [0, 3], [4], [6], [7]], [[2], [1, 5], [0], [3, 4], [6], [7]], [[2], [1], [5], [0, 3, 4], [6], [7]], [[2], [1, 5], [0], [3], [4, 6], [7]], [[2], [1], [5], [0, 3], [4, 6], [7]], [[2], [1], [5], [0], [3, 4, 6], [7]], [[2], [1], [5], [0, 3, 4], [6, 7]], [[2], [1, 5], [0, 3], [4, 6, 7]], [[2], [1, 5], [0], [3, 4, 6, 7]], [[2], [1], [5], [0, 3, 4, 6, 7]], [[2], [1, 5], [0, 3, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch750.2.2.2.1

theorem checked754 : fastSearch 7 10 [5, 2, 1, 0, 4, 3, 6, 7] = out754 :=
  of_decide_eq_true checkedBatch750.2.2.2.2

def out755 : List Schedule := []

def out756 : List Schedule := []

def out757 : List Schedule := []

def out758 : List Schedule := []

def out759 : List Schedule := []

private theorem checkedBatch755 :
    (decide (fastSearch 7 10 [2, 1, 5, 4, 0, 3, 6, 7] = out755) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 2, 4, 0, 3, 6, 7] = out756) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 2, 0, 4, 6, 3, 7] = out757) = true) ∧
    (decide (fastSearch 7 10 [1, 2, 5, 4, 0, 6, 3, 7] = out758) = true) ∧
    (decide (fastSearch 7 10 [5, 2, 1, 4, 0, 6, 3, 7] = out759) = true) := by decide +kernel

theorem checked755 : fastSearch 7 10 [2, 1, 5, 4, 0, 3, 6, 7] = out755 :=
  of_decide_eq_true checkedBatch755.1

theorem checked756 : fastSearch 7 10 [1, 5, 2, 4, 0, 3, 6, 7] = out756 :=
  of_decide_eq_true checkedBatch755.2.1

theorem checked757 : fastSearch 7 10 [1, 5, 2, 0, 4, 6, 3, 7] = out757 :=
  of_decide_eq_true checkedBatch755.2.2.1

theorem checked758 : fastSearch 7 10 [1, 2, 5, 4, 0, 6, 3, 7] = out758 :=
  of_decide_eq_true checkedBatch755.2.2.2.1

theorem checked759 : fastSearch 7 10 [5, 2, 1, 4, 0, 6, 3, 7] = out759 :=
  of_decide_eq_true checkedBatch755.2.2.2.2

end MarkedDeterminantCoverage7
