/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction37
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction37.checked740
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out740 : List Schedule := []

def out741 : List Schedule := []

def out742 : List Schedule := []

def out743 : List Schedule := []

def out744 : List Schedule := []

private theorem checkedBatch740 :
    (decide (fastSearch 6 13 [4, 3, 2, 1, 0, 7, 6, 5] = out740) = true) ∧
    (decide (fastSearch 6 13 [1, 0, 2, 3, 7, 6, 5, 4] = out741) = true) ∧
    (decide (fastSearch 6 13 [0, 2, 1, 3, 7, 6, 5, 4] = out742) = true) ∧
    (decide (fastSearch 6 13 [2, 1, 0, 3, 7, 6, 5, 4] = out743) = true) ∧
    (decide (fastSearch 6 13 [0, 1, 3, 2, 7, 6, 5, 4] = out744) = true) := by decide +kernel

theorem checked740 : fastSearch 6 13 [4, 3, 2, 1, 0, 7, 6, 5] = out740 :=
  of_decide_eq_true checkedBatch740.1

theorem checked741 : fastSearch 6 13 [1, 0, 2, 3, 7, 6, 5, 4] = out741 :=
  of_decide_eq_true checkedBatch740.2.1

theorem checked742 : fastSearch 6 13 [0, 2, 1, 3, 7, 6, 5, 4] = out742 :=
  of_decide_eq_true checkedBatch740.2.2.1

theorem checked743 : fastSearch 6 13 [2, 1, 0, 3, 7, 6, 5, 4] = out743 :=
  of_decide_eq_true checkedBatch740.2.2.2.1

theorem checked744 : fastSearch 6 13 [0, 1, 3, 2, 7, 6, 5, 4] = out744 :=
  of_decide_eq_true checkedBatch740.2.2.2.2

def out745 : List Schedule := []

def out746 : List Schedule := []

def out747 : List Schedule := []

def out748 : List Schedule := []

def out749 : List Schedule := []

private theorem checkedBatch745 :
    (decide (fastSearch 6 13 [1, 0, 3, 2, 7, 6, 5, 4] = out745) = true) ∧
    (decide (fastSearch 6 13 [0, 3, 2, 1, 7, 6, 5, 4] = out746) = true) ∧
    (decide (fastSearch 6 13 [3, 2, 1, 0, 7, 6, 5, 4] = out747) = true) ∧
    (decide (fastSearch 6 13 [0, 1, 2, 7, 6, 5, 4, 3] = out748) = true) ∧
    (decide (fastSearch 6 13 [1, 0, 2, 7, 6, 5, 4, 3] = out749) = true) := by decide +kernel

theorem checked745 : fastSearch 6 13 [1, 0, 3, 2, 7, 6, 5, 4] = out745 :=
  of_decide_eq_true checkedBatch745.1

theorem checked746 : fastSearch 6 13 [0, 3, 2, 1, 7, 6, 5, 4] = out746 :=
  of_decide_eq_true checkedBatch745.2.1

theorem checked747 : fastSearch 6 13 [3, 2, 1, 0, 7, 6, 5, 4] = out747 :=
  of_decide_eq_true checkedBatch745.2.2.1

theorem checked748 : fastSearch 6 13 [0, 1, 2, 7, 6, 5, 4, 3] = out748 :=
  of_decide_eq_true checkedBatch745.2.2.2.1

theorem checked749 : fastSearch 6 13 [1, 0, 2, 7, 6, 5, 4, 3] = out749 :=
  of_decide_eq_true checkedBatch745.2.2.2.2

def out750 : List Schedule := []

def out751 : List Schedule := []

def out752 : List Schedule := []

def out753 : List Schedule := []

def out754 : List Schedule := []

private theorem checkedBatch750 :
    (decide (fastSearch 6 13 [0, 2, 1, 7, 6, 5, 4, 3] = out750) = true) ∧
    (decide (fastSearch 6 13 [2, 1, 0, 7, 6, 5, 4, 3] = out751) = true) ∧
    (decide (fastSearch 6 13 [0, 1, 7, 6, 5, 4, 3, 2] = out752) = true) ∧
    (decide (fastSearch 6 13 [1, 0, 7, 6, 5, 4, 3, 2] = out753) = true) ∧
    (decide (fastSearch 6 13 [0, 7, 6, 5, 4, 3, 2, 1] = out754) = true) := by decide +kernel

theorem checked750 : fastSearch 6 13 [0, 2, 1, 7, 6, 5, 4, 3] = out750 :=
  of_decide_eq_true checkedBatch750.1

theorem checked751 : fastSearch 6 13 [2, 1, 0, 7, 6, 5, 4, 3] = out751 :=
  of_decide_eq_true checkedBatch750.2.1

theorem checked752 : fastSearch 6 13 [0, 1, 7, 6, 5, 4, 3, 2] = out752 :=
  of_decide_eq_true checkedBatch750.2.2.1

theorem checked753 : fastSearch 6 13 [1, 0, 7, 6, 5, 4, 3, 2] = out753 :=
  of_decide_eq_true checkedBatch750.2.2.2.1

theorem checked754 : fastSearch 6 13 [0, 7, 6, 5, 4, 3, 2, 1] = out754 :=
  of_decide_eq_true checkedBatch750.2.2.2.2

private theorem checkedBatch755 :
    (decide (fastNext 6 (List.range 8) = [[[0, 1, 2], [3], [4], [5], [6], [7]],
      [[0, 1], [2, 3], [4], [5], [6], [7]],
      [[0], [1, 2, 3], [4], [5], [6], [7]],
      [[0, 1], [2], [3, 4], [5], [6], [7]],
      [[0], [1, 2], [3, 4], [5], [6], [7]],
      [[0], [1], [2, 3, 4], [5], [6], [7]],
      [[0, 1, 2, 3, 4], [5], [6], [7]],
      [[0, 1], [2], [3], [4, 5], [6], [7]],
      [[0], [1, 2], [3], [4, 5], [6], [7]],
      [[0], [1], [2, 3], [4, 5], [6], [7]],
      [[0], [1], [2], [3, 4, 5], [6], [7]],
      [[0, 1, 2], [3, 4, 5], [6], [7]],
      [[0], [1, 2, 3, 4, 5], [6], [7]],
      [[0, 1, 2, 3, 4, 5], [6], [7]],
      [[0, 1, 2], [3], [4], [5, 6], [7]],
      [[0], [1, 2, 3], [4], [5, 6], [7]],
      [[0, 1, 2, 3], [4], [5, 6], [7]],
      [[0], [1], [2, 3, 4], [5, 6], [7]],
      [[0], [1, 2, 3, 4], [5, 6], [7]],
      [[0, 1, 2, 3, 4], [5, 6], [7]],
      [[0, 1, 2], [3], [4, 5, 6], [7]],
      [[0, 1], [2, 3], [4, 5, 6], [7]],
      [[0], [1, 2, 3], [4, 5, 6], [7]],
      [[0, 1, 2, 3], [4, 5, 6], [7]],
      [[0, 1], [2], [3, 4, 5, 6], [7]],
      [[0], [1, 2], [3, 4, 5, 6], [7]],
      [[0, 1, 2], [3, 4, 5, 6], [7]],
      [[0], [1], [2, 3, 4, 5, 6], [7]],
      [[0, 1], [2, 3, 4, 5, 6], [7]],
      [[0], [1, 2, 3, 4, 5, 6], [7]],
      [[0, 1, 2, 3, 4, 5, 6], [7]],
      [[0, 1, 2], [3], [4], [5], [6, 7]],
      [[0], [1, 2, 3], [4], [5], [6, 7]],
      [[0, 1, 2, 3], [4], [5], [6, 7]],
      [[0], [1], [2, 3, 4], [5], [6, 7]],
      [[0], [1, 2, 3, 4], [5], [6, 7]],
      [[0, 1, 2, 3, 4], [5], [6, 7]],
      [[0, 1], [2, 3], [4, 5], [6, 7]],
      [[0, 1, 2, 3], [4, 5], [6, 7]],
      [[0], [1], [2], [3, 4, 5], [6, 7]],
      [[0, 1, 2], [3, 4, 5], [6, 7]],
      [[0], [1], [2, 3, 4, 5], [6, 7]],
      [[0, 1], [2, 3, 4, 5], [6, 7]],
      [[0], [1, 2, 3, 4, 5], [6, 7]],
      [[0, 1, 2, 3, 4, 5], [6, 7]],
      [[0], [1], [2], [3], [4], [5, 6, 7]],
      [[0, 1, 2], [3], [4], [5, 6, 7]],
      [[0, 1], [2, 3], [4], [5, 6, 7]],
      [[0], [1, 2, 3], [4], [5, 6, 7]],
      [[0, 1, 2, 3], [4], [5, 6, 7]],
      [[0, 1], [2], [3, 4], [5, 6, 7]],
      [[0], [1, 2], [3, 4], [5, 6, 7]],
      [[0, 1, 2], [3, 4], [5, 6, 7]],
      [[0], [1], [2, 3, 4], [5, 6, 7]],
      [[0, 1], [2, 3, 4], [5, 6, 7]],
      [[0], [1, 2, 3, 4], [5, 6, 7]],
      [[0, 1, 2, 3, 4], [5, 6, 7]],
      [[0, 1], [2], [3], [4, 5, 6, 7]],
      [[0], [1, 2], [3], [4, 5, 6, 7]],
      [[0, 1, 2], [3], [4, 5, 6, 7]],
      [[0], [1], [2, 3], [4, 5, 6, 7]],
      [[0, 1], [2, 3], [4, 5, 6, 7]],
      [[0], [1, 2, 3], [4, 5, 6, 7]],
      [[0, 1, 2, 3], [4, 5, 6, 7]],
      [[0], [1], [2], [3, 4, 5, 6, 7]],
      [[0, 1], [2], [3, 4, 5, 6, 7]],
      [[0], [1, 2], [3, 4, 5, 6, 7]],
      [[0, 1, 2], [3, 4, 5, 6, 7]],
      [[0], [1], [2, 3, 4, 5, 6, 7]],
      [[0, 1], [2, 3, 4, 5, 6, 7]],
      [[0], [1, 2, 3, 4, 5, 6, 7]]]) = true) := by decide +kernel

theorem next755 : fastNext 6 (List.range 8) = [[[0, 1, 2], [3], [4], [5], [6], [7]], [[0, 1], [2, 3], [4], [5], [6], [7]], [[0], [1, 2, 3], [4], [5], [6], [7]], [[0, 1], [2], [3, 4], [5], [6], [7]], [[0], [1, 2], [3, 4], [5], [6], [7]], [[0], [1], [2, 3, 4], [5], [6], [7]], [[0, 1, 2, 3, 4], [5], [6], [7]], [[0, 1], [2], [3], [4, 5], [6], [7]], [[0], [1, 2], [3], [4, 5], [6], [7]], [[0], [1], [2, 3], [4, 5], [6], [7]], [[0], [1], [2], [3, 4, 5], [6], [7]], [[0, 1, 2], [3, 4, 5], [6], [7]], [[0], [1, 2, 3, 4, 5], [6], [7]], [[0, 1, 2, 3, 4, 5], [6], [7]], [[0, 1, 2], [3], [4], [5, 6], [7]], [[0], [1, 2, 3], [4], [5, 6], [7]], [[0, 1, 2, 3], [4], [5, 6], [7]], [[0], [1], [2, 3, 4], [5, 6], [7]], [[0], [1, 2, 3, 4], [5, 6], [7]], [[0, 1, 2, 3, 4], [5, 6], [7]], [[0, 1, 2], [3], [4, 5, 6], [7]], [[0, 1], [2, 3], [4, 5, 6], [7]], [[0], [1, 2, 3], [4, 5, 6], [7]], [[0, 1, 2, 3], [4, 5, 6], [7]], [[0, 1], [2], [3, 4, 5, 6], [7]], [[0], [1, 2], [3, 4, 5, 6], [7]], [[0, 1, 2], [3, 4, 5, 6], [7]], [[0], [1], [2, 3, 4, 5, 6], [7]], [[0, 1], [2, 3, 4, 5, 6], [7]], [[0], [1, 2, 3, 4, 5, 6], [7]], [[0, 1, 2, 3, 4, 5, 6], [7]], [[0, 1, 2], [3], [4], [5], [6, 7]], [[0], [1, 2, 3], [4], [5], [6, 7]], [[0, 1, 2, 3], [4], [5], [6, 7]], [[0], [1], [2, 3, 4], [5], [6, 7]], [[0], [1, 2, 3, 4], [5], [6, 7]], [[0, 1, 2, 3, 4], [5], [6, 7]], [[0, 1], [2, 3], [4, 5], [6, 7]], [[0, 1, 2, 3], [4, 5], [6, 7]], [[0], [1], [2], [3, 4, 5], [6, 7]], [[0, 1, 2], [3, 4, 5], [6, 7]], [[0], [1], [2, 3, 4, 5], [6, 7]], [[0, 1], [2, 3, 4, 5], [6, 7]], [[0], [1, 2, 3, 4, 5], [6, 7]], [[0, 1, 2, 3, 4, 5], [6, 7]], [[0], [1], [2], [3], [4], [5, 6, 7]], [[0, 1, 2], [3], [4], [5, 6, 7]], [[0, 1], [2, 3], [4], [5, 6, 7]], [[0], [1, 2, 3], [4], [5, 6, 7]], [[0, 1, 2, 3], [4], [5, 6, 7]], [[0, 1], [2], [3, 4], [5, 6, 7]], [[0], [1, 2], [3, 4], [5, 6, 7]], [[0, 1, 2], [3, 4], [5, 6, 7]], [[0], [1], [2, 3, 4], [5, 6, 7]], [[0, 1], [2, 3, 4], [5, 6, 7]], [[0], [1, 2, 3, 4], [5, 6, 7]], [[0, 1, 2, 3, 4], [5, 6, 7]], [[0, 1], [2], [3], [4, 5, 6, 7]], [[0], [1, 2], [3], [4, 5, 6, 7]], [[0, 1, 2], [3], [4, 5, 6, 7]], [[0], [1], [2, 3], [4, 5, 6, 7]], [[0, 1], [2, 3], [4, 5, 6, 7]], [[0], [1, 2, 3], [4, 5, 6, 7]], [[0, 1, 2, 3], [4, 5, 6, 7]], [[0], [1], [2], [3, 4, 5, 6, 7]], [[0, 1], [2], [3, 4, 5, 6, 7]], [[0], [1, 2], [3, 4, 5, 6, 7]], [[0, 1, 2], [3, 4, 5, 6, 7]], [[0], [1], [2, 3, 4, 5, 6, 7]], [[0, 1], [2, 3, 4, 5, 6, 7]], [[0], [1, 2, 3, 4, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch755

end MarkedDeterminantCoverage6
