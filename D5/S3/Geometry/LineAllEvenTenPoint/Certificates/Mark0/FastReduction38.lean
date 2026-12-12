/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction38
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction38.checked760
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out760 : List Schedule := []

def out761 : List Schedule := []

def out762 : List Schedule := []

def out763 : List Schedule := []

def out764 : List Schedule := []

private theorem checkedBatch760 :
    (decide (fastSearch 0 10 [0, 2, 6, 4, 1, 5, 7, 3] = out760) = true) ∧
    (decide (fastSearch 0 10 [6, 2, 0, 4, 1, 5, 7, 3] = out761) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 6, 1, 5, 4, 7, 3] = out762) = true) ∧
    (decide (fastSearch 0 10 [6, 2, 0, 1, 5, 4, 7, 3] = out763) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 2, 5, 4, 1, 7, 3] = out764) = true) := by decide +kernel

theorem checked760 : fastSearch 0 10 [0, 2, 6, 4, 1, 5, 7, 3] = out760 :=
  of_decide_eq_true checkedBatch760.1

theorem checked761 : fastSearch 0 10 [6, 2, 0, 4, 1, 5, 7, 3] = out761 :=
  of_decide_eq_true checkedBatch760.2.1

theorem checked762 : fastSearch 0 10 [0, 2, 6, 1, 5, 4, 7, 3] = out762 :=
  of_decide_eq_true checkedBatch760.2.2.1

theorem checked763 : fastSearch 0 10 [6, 2, 0, 1, 5, 4, 7, 3] = out763 :=
  of_decide_eq_true checkedBatch760.2.2.2.1

theorem checked764 : fastSearch 0 10 [0, 6, 2, 5, 4, 1, 7, 3] = out764 :=
  of_decide_eq_true checkedBatch760.2.2.2.2

def out765 : List Schedule := []

def out767 : List Schedule := []

def out768 : List Schedule := []

def out769 : List Schedule := []

private theorem checkedBatch765 :
    (decide (fastSearch 0 10 [6, 2, 0, 5, 4, 1, 7, 3] = out765) = true) ∧
    (decide (fastNext 0 [0, 2, 6, 1, 4, 5, 3, 7] = [[[0], [2, 6], [1, 4], [5], [3], [7]],
      [[0], [2, 6], [1], [4, 5], [3], [7]],
      [[0], [2], [6], [1, 4, 5], [3], [7]],
      [[0, 2], [6], [1, 4, 5], [3], [7]],
      [[0, 2, 6], [1, 4, 5], [3], [7]],
      [[0], [2, 6], [1], [4], [5], [3, 7]],
      [[0], [2], [6], [1, 4], [5], [3, 7]],
      [[0, 2, 6], [1, 4], [5], [3, 7]],
      [[0], [2], [6], [1], [4, 5], [3, 7]],
      [[0, 2, 6], [1], [4, 5], [3, 7]],
      [[0], [2, 6], [1, 4, 5], [3, 7]],
      [[0, 2, 6], [1, 4, 5], [3, 7]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 2, 4, 1, 3, 7, 5] = out767) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 2, 1, 4, 7, 3, 5] = out768) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 6, 4, 1, 7, 3, 5] = out769) = true) := by decide +kernel

theorem checked765 : fastSearch 0 10 [6, 2, 0, 5, 4, 1, 7, 3] = out765 :=
  of_decide_eq_true checkedBatch765.1

theorem next766 : fastNext 0 [0, 2, 6, 1, 4, 5, 3, 7] = [[[0], [2, 6], [1, 4], [5], [3], [7]], [[0], [2, 6], [1], [4, 5], [3], [7]], [[0], [2], [6], [1, 4, 5], [3], [7]], [[0, 2], [6], [1, 4, 5], [3], [7]], [[0, 2, 6], [1, 4, 5], [3], [7]], [[0], [2, 6], [1], [4], [5], [3, 7]], [[0], [2], [6], [1, 4], [5], [3, 7]], [[0, 2, 6], [1, 4], [5], [3, 7]], [[0], [2], [6], [1], [4, 5], [3, 7]], [[0, 2, 6], [1], [4, 5], [3, 7]], [[0], [2, 6], [1, 4, 5], [3, 7]], [[0, 2, 6], [1, 4, 5], [3, 7]]] :=
  of_decide_eq_true checkedBatch765.2.1

theorem checked767 : fastSearch 0 10 [0, 6, 2, 4, 1, 3, 7, 5] = out767 :=
  of_decide_eq_true checkedBatch765.2.2.1

theorem checked768 : fastSearch 0 10 [0, 6, 2, 1, 4, 7, 3, 5] = out768 :=
  of_decide_eq_true checkedBatch765.2.2.2.1

theorem checked769 : fastSearch 0 10 [0, 2, 6, 4, 1, 7, 3, 5] = out769 :=
  of_decide_eq_true checkedBatch765.2.2.2.2

def out770 : List Schedule := []

def out772 : List Schedule := []

def out773 : List Schedule := []

private theorem checkedBatch770 :
    (decide (fastSearch 0 10 [6, 2, 0, 4, 1, 7, 3, 5] = out770) = true) ∧
    (decide (fastNext 0 [0, 2, 6, 1, 4, 3, 7, 5] = [[[0], [2, 6], [1, 4], [3], [7], [5]],
      [[0], [2, 6], [1], [4], [3, 7], [5]],
      [[0], [2], [6], [1, 4], [3, 7], [5]],
      [[0, 2, 6], [1, 4], [3, 7], [5]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 1, 6, 4, 7, 5, 3] = out772) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 1, 6, 4, 7, 5, 3] = out773) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 6, 4, 3, 5, 7] = [[[0], [2], [1, 6], [4], [3, 5], [7]],
      [[0], [2], [1, 6], [4], [3], [5, 7]],
      [[0], [2], [1], [6], [4], [3, 5, 7]],
      [[0, 2], [1], [6], [4], [3, 5, 7]]]) = true) := by decide +kernel

theorem checked770 : fastSearch 0 10 [6, 2, 0, 4, 1, 7, 3, 5] = out770 :=
  of_decide_eq_true checkedBatch770.1

theorem next771 : fastNext 0 [0, 2, 6, 1, 4, 3, 7, 5] = [[[0], [2, 6], [1, 4], [3], [7], [5]], [[0], [2, 6], [1], [4], [3, 7], [5]], [[0], [2], [6], [1, 4], [3, 7], [5]], [[0, 2, 6], [1, 4], [3, 7], [5]]] :=
  of_decide_eq_true checkedBatch770.2.1

theorem checked772 : fastSearch 0 11 [0, 2, 1, 6, 4, 7, 5, 3] = out772 :=
  of_decide_eq_true checkedBatch770.2.2.1

theorem checked773 : fastSearch 0 11 [2, 0, 1, 6, 4, 7, 5, 3] = out773 :=
  of_decide_eq_true checkedBatch770.2.2.2.1

theorem next774 : fastNext 0 [0, 2, 1, 6, 4, 3, 5, 7] = [[[0], [2], [1, 6], [4], [3, 5], [7]], [[0], [2], [1, 6], [4], [3], [5, 7]], [[0], [2], [1], [6], [4], [3, 5, 7]], [[0, 2], [1], [6], [4], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch770.2.2.2.2

def out775 : List Schedule := []

def out776 : List Schedule := []

def out777 : List Schedule := []

def out778 : List Schedule := []

def out779 : List Schedule := []

private theorem checkedBatch775 :
    (decide (fastSearch 0 12 [2, 0, 1, 6, 4, 3, 5, 7] = out775) = true) ∧
    (decide (fastSearch 0 12 [2, 0, 6, 4, 3, 1, 5, 7] = out776) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 2, 4, 1, 6, 7, 5] = out777) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 3, 2, 4, 1, 7, 5] = out778) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 6, 4, 7, 1, 5] = out779) = true) := by decide +kernel

theorem checked775 : fastSearch 0 12 [2, 0, 1, 6, 4, 3, 5, 7] = out775 :=
  of_decide_eq_true checkedBatch775.1

theorem checked776 : fastSearch 0 12 [2, 0, 6, 4, 3, 1, 5, 7] = out776 :=
  of_decide_eq_true checkedBatch775.2.1

theorem checked777 : fastSearch 0 11 [0, 3, 2, 4, 1, 6, 7, 5] = out777 :=
  of_decide_eq_true checkedBatch775.2.2.1

theorem checked778 : fastSearch 0 10 [0, 6, 3, 2, 4, 1, 7, 5] = out778 :=
  of_decide_eq_true checkedBatch775.2.2.2.1

theorem checked779 : fastSearch 0 10 [0, 3, 2, 6, 4, 7, 1, 5] = out779 :=
  of_decide_eq_true checkedBatch775.2.2.2.2

end MarkedDeterminantCoverage0
