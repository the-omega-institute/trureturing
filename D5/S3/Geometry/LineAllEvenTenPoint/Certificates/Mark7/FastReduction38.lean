/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction38
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction38.checked760
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out760 : List Schedule := []

def out761 : List Schedule := []

def out762 : List Schedule := []

def out763 : List Schedule := []

private theorem checkedBatch760 :
    (decide (fastSearch 7 10 [5, 2, 1, 0, 4, 3, 7, 6] = out760) = true) ∧
    (decide (fastSearch 7 10 [5, 2, 1, 0, 4, 7, 6, 3] = out761) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 5, 4, 0, 7, 6, 3] = out762) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 2, 4, 0, 7, 6, 3] = out763) = true) ∧
    (decide (fastNext 7 [1, 2, 5, 0, 4, 3, 6, 7] = [[[1, 2, 5], [0], [4], [3], [6], [7]],
      [[1, 2], [5], [0, 4], [3], [6], [7]],
      [[1], [2, 5], [0, 4], [3], [6], [7]],
      [[1, 2], [5], [0], [4], [3, 6], [7]],
      [[1], [2, 5], [0], [4], [3, 6], [7]],
      [[1], [2], [5], [0, 4], [3, 6], [7]],
      [[1, 2, 5], [0, 4], [3, 6], [7]],
      [[1, 2, 5], [0], [4], [3], [6, 7]],
      [[1, 2, 5], [0], [4], [3, 6, 7]],
      [[1, 2], [5], [0, 4], [3, 6, 7]],
      [[1], [2, 5], [0, 4], [3, 6, 7]],
      [[1, 2, 5], [0, 4], [3, 6, 7]]]) = true) := by decide +kernel

theorem checked760 : fastSearch 7 10 [5, 2, 1, 0, 4, 3, 7, 6] = out760 :=
  of_decide_eq_true checkedBatch760.1

theorem checked761 : fastSearch 7 10 [5, 2, 1, 0, 4, 7, 6, 3] = out761 :=
  of_decide_eq_true checkedBatch760.2.1

theorem checked762 : fastSearch 7 10 [2, 1, 5, 4, 0, 7, 6, 3] = out762 :=
  of_decide_eq_true checkedBatch760.2.2.1

theorem checked763 : fastSearch 7 10 [1, 5, 2, 4, 0, 7, 6, 3] = out763 :=
  of_decide_eq_true checkedBatch760.2.2.2.1

theorem next764 : fastNext 7 [1, 2, 5, 0, 4, 3, 6, 7] = [[[1, 2, 5], [0], [4], [3], [6], [7]], [[1, 2], [5], [0, 4], [3], [6], [7]], [[1], [2, 5], [0, 4], [3], [6], [7]], [[1, 2], [5], [0], [4], [3, 6], [7]], [[1], [2, 5], [0], [4], [3, 6], [7]], [[1], [2], [5], [0, 4], [3, 6], [7]], [[1, 2, 5], [0, 4], [3, 6], [7]], [[1, 2, 5], [0], [4], [3], [6, 7]], [[1, 2, 5], [0], [4], [3, 6, 7]], [[1, 2], [5], [0, 4], [3, 6, 7]], [[1], [2, 5], [0, 4], [3, 6, 7]], [[1, 2, 5], [0, 4], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch760.2.2.2.2

def out765 : List Schedule := []

def out766 : List Schedule := []

def out767 : List Schedule := []

def out768 : List Schedule := []

def out769 : List Schedule := []

private theorem checkedBatch765 :
    (decide (fastSearch 7 11 [2, 1, 0, 5, 3, 6, 4, 7] = out765) = true) ∧
    (decide (fastSearch 7 10 [5, 2, 1, 0, 3, 6, 4, 7] = out766) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 2, 3, 0, 6, 4, 7] = out767) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 5, 0, 6, 3, 4, 7] = out768) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 2, 0, 6, 3, 4, 7] = out769) = true) := by decide +kernel

theorem checked765 : fastSearch 7 11 [2, 1, 0, 5, 3, 6, 4, 7] = out765 :=
  of_decide_eq_true checkedBatch765.1

theorem checked766 : fastSearch 7 10 [5, 2, 1, 0, 3, 6, 4, 7] = out766 :=
  of_decide_eq_true checkedBatch765.2.1

theorem checked767 : fastSearch 7 10 [1, 5, 2, 3, 0, 6, 4, 7] = out767 :=
  of_decide_eq_true checkedBatch765.2.2.1

theorem checked768 : fastSearch 7 10 [2, 1, 5, 0, 6, 3, 4, 7] = out768 :=
  of_decide_eq_true checkedBatch765.2.2.2.1

theorem checked769 : fastSearch 7 10 [1, 5, 2, 0, 6, 3, 4, 7] = out769 :=
  of_decide_eq_true checkedBatch765.2.2.2.2

def out770 : List Schedule := []

def out771 : List Schedule := []

def out772 : List Schedule := []

def out773 : List Schedule := []

def out774 : List Schedule := []

private theorem checkedBatch770 :
    (decide (fastSearch 7 10 [1, 2, 5, 6, 3, 0, 4, 7] = out770) = true) ∧
    (decide (fastSearch 7 10 [5, 2, 1, 6, 3, 0, 4, 7] = out771) = true) ∧
    (decide (fastSearch 7 10 [5, 2, 1, 0, 3, 6, 7, 4] = out772) = true) ∧
    (decide (fastSearch 7 10 [1, 2, 5, 6, 3, 0, 7, 4] = out773) = true) ∧
    (decide (fastSearch 7 10 [5, 2, 1, 6, 3, 0, 7, 4] = out774) = true) := by decide +kernel

theorem checked770 : fastSearch 7 10 [1, 2, 5, 6, 3, 0, 4, 7] = out770 :=
  of_decide_eq_true checkedBatch770.1

theorem checked771 : fastSearch 7 10 [5, 2, 1, 6, 3, 0, 4, 7] = out771 :=
  of_decide_eq_true checkedBatch770.2.1

theorem checked772 : fastSearch 7 10 [5, 2, 1, 0, 3, 6, 7, 4] = out772 :=
  of_decide_eq_true checkedBatch770.2.2.1

theorem checked773 : fastSearch 7 10 [1, 2, 5, 6, 3, 0, 7, 4] = out773 :=
  of_decide_eq_true checkedBatch770.2.2.2.1

theorem checked774 : fastSearch 7 10 [5, 2, 1, 6, 3, 0, 7, 4] = out774 :=
  of_decide_eq_true checkedBatch770.2.2.2.2

def out776 : List Schedule := []

def out777 : List Schedule := []

def out778 : List Schedule := []

def out779 : List Schedule := []

private theorem checkedBatch775 :
    (decide (fastNext 7 [1, 2, 5, 0, 3, 6, 4, 7] = [[[1, 2, 5], [0], [3], [6], [4], [7]],
      [[1, 2], [5], [0, 3], [6], [4], [7]],
      [[1], [2, 5], [0, 3], [6], [4], [7]],
      [[1, 2], [5], [0], [3, 6], [4], [7]],
      [[1], [2, 5], [0], [3, 6], [4], [7]],
      [[1], [2], [5], [0, 3, 6], [4], [7]],
      [[1, 2, 5], [0, 3, 6], [4], [7]],
      [[1, 2, 5], [0], [3], [6], [4, 7]],
      [[1], [2], [5], [0, 3, 6], [4, 7]],
      [[1, 2, 5], [0, 3, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [1, 2, 0, 5, 6, 4, 3, 7] = out776) = true) ∧
    (decide (fastSearch 7 11 [2, 1, 5, 0, 6, 4, 3, 7] = out777) = true) ∧
    (decide (fastSearch 7 11 [2, 1, 5, 0, 4, 3, 7, 6] = out778) = true) ∧
    (decide (fastSearch 7 11 [2, 1, 5, 0, 3, 7, 6, 4] = out779) = true) := by decide +kernel

theorem next775 : fastNext 7 [1, 2, 5, 0, 3, 6, 4, 7] = [[[1, 2, 5], [0], [3], [6], [4], [7]], [[1, 2], [5], [0, 3], [6], [4], [7]], [[1], [2, 5], [0, 3], [6], [4], [7]], [[1, 2], [5], [0], [3, 6], [4], [7]], [[1], [2, 5], [0], [3, 6], [4], [7]], [[1], [2], [5], [0, 3, 6], [4], [7]], [[1, 2, 5], [0, 3, 6], [4], [7]], [[1, 2, 5], [0], [3], [6], [4, 7]], [[1], [2], [5], [0, 3, 6], [4, 7]], [[1, 2, 5], [0, 3, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch775.1

theorem checked776 : fastSearch 7 11 [1, 2, 0, 5, 6, 4, 3, 7] = out776 :=
  of_decide_eq_true checkedBatch775.2.1

theorem checked777 : fastSearch 7 11 [2, 1, 5, 0, 6, 4, 3, 7] = out777 :=
  of_decide_eq_true checkedBatch775.2.2.1

theorem checked778 : fastSearch 7 11 [2, 1, 5, 0, 4, 3, 7, 6] = out778 :=
  of_decide_eq_true checkedBatch775.2.2.2.1

theorem checked779 : fastSearch 7 11 [2, 1, 5, 0, 3, 7, 6, 4] = out779 :=
  of_decide_eq_true checkedBatch775.2.2.2.2

end MarkedDeterminantCoverage7
