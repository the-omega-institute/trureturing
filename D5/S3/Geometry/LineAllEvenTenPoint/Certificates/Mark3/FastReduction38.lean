/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction38
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction38.checked760
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out760 : List Schedule := []

def out761 : List Schedule := []

def out763 : List Schedule := []

def out764 : List Schedule := []

private theorem checkedBatch760 :
    (decide (fastSearch 3 11 [0, 6, 3, 1, 7, 5, 2, 4] = out760) = true) ∧
    (decide (fastSearch 3 11 [6, 3, 1, 0, 7, 5, 2, 4] = out761) = true) ∧
    (decide (fastNext 3 [0, 1, 3, 6, 2, 5, 7, 4] = [[[0], [1, 3, 6], [2], [5], [7], [4]],
      [[0, 1], [3], [6], [2, 5], [7], [4]],
      [[0, 1, 3, 6], [2, 5], [7], [4]],
      [[0, 1], [3], [6], [2], [5, 7], [4]],
      [[0, 1, 3, 6], [2], [5, 7], [4]],
      [[0], [1], [3], [6], [2, 5, 7], [4]],
      [[0], [1, 3], [6], [2, 5, 7], [4]],
      [[0, 1, 3], [6], [2, 5, 7], [4]],
      [[0], [1], [3, 6], [2, 5, 7], [4]],
      [[0], [1, 3, 6], [2, 5, 7], [4]],
      [[0, 1, 3, 6], [2, 5, 7], [4]]]) = true) ∧
    (decide (fastSearch 3 11 [3, 1, 6, 0, 5, 2, 7, 4] = out763) = true) ∧
    (decide (fastSearch 3 11 [3, 1, 6, 0, 2, 7, 5, 4] = out764) = true) := by decide +kernel

theorem checked760 : fastSearch 3 11 [0, 6, 3, 1, 7, 5, 2, 4] = out760 :=
  of_decide_eq_true checkedBatch760.1

theorem checked761 : fastSearch 3 11 [6, 3, 1, 0, 7, 5, 2, 4] = out761 :=
  of_decide_eq_true checkedBatch760.2.1

theorem next762 : fastNext 3 [0, 1, 3, 6, 2, 5, 7, 4] = [[[0], [1, 3, 6], [2], [5], [7], [4]], [[0, 1], [3], [6], [2, 5], [7], [4]], [[0, 1, 3, 6], [2, 5], [7], [4]], [[0, 1], [3], [6], [2], [5, 7], [4]], [[0, 1, 3, 6], [2], [5, 7], [4]], [[0], [1], [3], [6], [2, 5, 7], [4]], [[0], [1, 3], [6], [2, 5, 7], [4]], [[0, 1, 3], [6], [2, 5, 7], [4]], [[0], [1], [3, 6], [2, 5, 7], [4]], [[0], [1, 3, 6], [2, 5, 7], [4]], [[0, 1, 3, 6], [2, 5, 7], [4]]] :=
  of_decide_eq_true checkedBatch760.2.2.1

theorem checked763 : fastSearch 3 11 [3, 1, 6, 0, 5, 2, 7, 4] = out763 :=
  of_decide_eq_true checkedBatch760.2.2.2.1

theorem checked764 : fastSearch 3 11 [3, 1, 6, 0, 2, 7, 5, 4] = out764 :=
  of_decide_eq_true checkedBatch760.2.2.2.2

def out767 : List Schedule := []

def out768 : List Schedule := []

def out769 : List Schedule := []

private theorem checkedBatch765 :
    (decide (fastNext 3 [3, 1, 0, 6, 2, 5, 7, 4] = [[[3], [1], [0, 6], [2, 5], [7], [4]],
      [[3], [1], [0, 6], [2], [5, 7], [4]],
      [[3], [1], [0], [6], [2, 5, 7], [4]]]) = true) ∧
    (decide (fastNext 3 [0, 1, 3, 2, 6, 5, 4, 7] = [[[0, 1], [3], [2, 6], [5], [4], [7]],
      [[0, 1], [3], [2], [6], [5], [4, 7]],
      [[0], [1], [3], [2, 6], [5], [4, 7]],
      [[0, 1, 3], [2, 6], [5], [4, 7]]]) = true) ∧
    (decide (fastSearch 3 13 [0, 3, 2, 1, 6, 5, 4, 7] = out767) = true) ∧
    (decide (fastSearch 3 13 [3, 2, 1, 0, 6, 5, 4, 7] = out768) = true) ∧
    (decide (fastSearch 3 13 [1, 0, 2, 6, 5, 4, 3, 7] = out769) = true) := by decide +kernel

theorem next765 : fastNext 3 [3, 1, 0, 6, 2, 5, 7, 4] = [[[3], [1], [0, 6], [2, 5], [7], [4]], [[3], [1], [0, 6], [2], [5, 7], [4]], [[3], [1], [0], [6], [2, 5, 7], [4]]] :=
  of_decide_eq_true checkedBatch765.1

theorem next766 : fastNext 3 [0, 1, 3, 2, 6, 5, 4, 7] = [[[0, 1], [3], [2, 6], [5], [4], [7]], [[0, 1], [3], [2], [6], [5], [4, 7]], [[0], [1], [3], [2, 6], [5], [4, 7]], [[0, 1, 3], [2, 6], [5], [4, 7]]] :=
  of_decide_eq_true checkedBatch765.2.1

theorem checked767 : fastSearch 3 13 [0, 3, 2, 1, 6, 5, 4, 7] = out767 :=
  of_decide_eq_true checkedBatch765.2.2.1

theorem checked768 : fastSearch 3 13 [3, 2, 1, 0, 6, 5, 4, 7] = out768 :=
  of_decide_eq_true checkedBatch765.2.2.2.1

theorem checked769 : fastSearch 3 13 [1, 0, 2, 6, 5, 4, 3, 7] = out769 :=
  of_decide_eq_true checkedBatch765.2.2.2.2

def out770 : List Schedule := []

def out771 : List Schedule := []

def out772 : List Schedule := []

def out773 : List Schedule := []

def out774 : List Schedule := []

private theorem checkedBatch770 :
    (decide (fastSearch 3 13 [0, 2, 1, 6, 5, 4, 3, 7] = out770) = true) ∧
    (decide (fastSearch 3 13 [2, 1, 0, 6, 5, 4, 3, 7] = out771) = true) ∧
    (decide (fastSearch 3 13 [0, 1, 6, 5, 4, 3, 2, 7] = out772) = true) ∧
    (decide (fastSearch 3 13 [1, 0, 6, 5, 4, 3, 2, 7] = out773) = true) ∧
    (decide (fastSearch 3 13 [0, 6, 5, 4, 3, 2, 1, 7] = out774) = true) := by decide +kernel

theorem checked770 : fastSearch 3 13 [0, 2, 1, 6, 5, 4, 3, 7] = out770 :=
  of_decide_eq_true checkedBatch770.1

theorem checked771 : fastSearch 3 13 [2, 1, 0, 6, 5, 4, 3, 7] = out771 :=
  of_decide_eq_true checkedBatch770.2.1

theorem checked772 : fastSearch 3 13 [0, 1, 6, 5, 4, 3, 2, 7] = out772 :=
  of_decide_eq_true checkedBatch770.2.2.1

theorem checked773 : fastSearch 3 13 [1, 0, 6, 5, 4, 3, 2, 7] = out773 :=
  of_decide_eq_true checkedBatch770.2.2.2.1

theorem checked774 : fastSearch 3 13 [0, 6, 5, 4, 3, 2, 1, 7] = out774 :=
  of_decide_eq_true checkedBatch770.2.2.2.2

def out775 : List Schedule := []

def out776 : List Schedule := []

def out777 : List Schedule := []

def out778 : List Schedule := [[[[2], [1, 4], [3], [7], [0, 5], [6]], [[2], [4], [1, 3, 7], [5], [0], [6]], [[2], [4], [7], [3], [1, 5], [0, 6]], [[2, 4, 7], [3, 5], [1], [6], [0]], [[7], [4], [2, 5], [3], [1, 6], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

def out779 : List Schedule := []

private theorem checkedBatch775 :
    (decide (fastSearch 3 13 [6, 5, 4, 3, 2, 1, 0, 7] = out775) = true) ∧
    (decide (fastSearch 3 12 [1, 5, 4, 3, 2, 0, 7, 6] = out776) = true) ∧
    (decide (fastSearch 3 10 [4, 2, 1, 3, 0, 7, 5, 6] = out777) = true) ∧
    (decide (fastSearch 3 10 [2, 1, 4, 3, 7, 0, 5, 6] = out778) = true) ∧
    (decide (fastSearch 3 10 [1, 4, 2, 3, 7, 0, 5, 6] = out779) = true) := by decide +kernel

theorem checked775 : fastSearch 3 13 [6, 5, 4, 3, 2, 1, 0, 7] = out775 :=
  of_decide_eq_true checkedBatch775.1

theorem checked776 : fastSearch 3 12 [1, 5, 4, 3, 2, 0, 7, 6] = out776 :=
  of_decide_eq_true checkedBatch775.2.1

theorem checked777 : fastSearch 3 10 [4, 2, 1, 3, 0, 7, 5, 6] = out777 :=
  of_decide_eq_true checkedBatch775.2.2.1

theorem checked778 : fastSearch 3 10 [2, 1, 4, 3, 7, 0, 5, 6] = out778 :=
  of_decide_eq_true checkedBatch775.2.2.2.1

theorem checked779 : fastSearch 3 10 [1, 4, 2, 3, 7, 0, 5, 6] = out779 :=
  of_decide_eq_true checkedBatch775.2.2.2.2

end MarkedDeterminantCoverage3
