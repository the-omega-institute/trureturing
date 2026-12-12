/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction40
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction40.checked800
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out800 : List Schedule := []

def out802 : List Schedule := []

def out804 : List Schedule := []

private theorem checkedBatch800 :
    (decide (fastSearch 3 9 [7, 2, 1, 3, 6, 4, 0, 5] = out800) = true) ∧
    (decide (fastNext 3 [1, 2, 7, 3, 0, 4, 6, 5] = [[[1, 2, 7], [3], [0], [4], [6], [5]],
      [[1, 2], [7], [3], [0, 4], [6], [5]],
      [[1], [2, 7], [3], [0, 4], [6], [5]],
      [[1, 2], [7], [3], [0], [4, 6], [5]],
      [[1], [2, 7], [3], [0], [4, 6], [5]],
      [[1], [2], [7], [3], [0, 4, 6], [5]],
      [[1, 2, 7], [3], [0, 4, 6], [5]]]) = true) ∧
    (decide (fastSearch 3 10 [2, 1, 7, 3, 0, 6, 4, 5] = out802) = true) ∧
    (decide (fastNext 3 [1, 2, 0, 3, 7, 4, 6, 5] = [[[1], [2], [0, 3, 7], [4], [6], [5]],
      [[1, 2], [0], [3], [7], [4, 6], [5]],
      [[1, 2], [0, 3, 7], [4, 6], [5]]]) = true) ∧
    (decide (fastSearch 3 11 [2, 1, 3, 0, 7, 4, 6, 5] = out804) = true) := by decide +kernel

theorem checked800 : fastSearch 3 9 [7, 2, 1, 3, 6, 4, 0, 5] = out800 :=
  of_decide_eq_true checkedBatch800.1

theorem next801 : fastNext 3 [1, 2, 7, 3, 0, 4, 6, 5] = [[[1, 2, 7], [3], [0], [4], [6], [5]], [[1, 2], [7], [3], [0, 4], [6], [5]], [[1], [2, 7], [3], [0, 4], [6], [5]], [[1, 2], [7], [3], [0], [4, 6], [5]], [[1], [2, 7], [3], [0], [4, 6], [5]], [[1], [2], [7], [3], [0, 4, 6], [5]], [[1, 2, 7], [3], [0, 4, 6], [5]]] :=
  of_decide_eq_true checkedBatch800.2.1

theorem checked802 : fastSearch 3 10 [2, 1, 7, 3, 0, 6, 4, 5] = out802 :=
  of_decide_eq_true checkedBatch800.2.2.1

theorem next803 : fastNext 3 [1, 2, 0, 3, 7, 4, 6, 5] = [[[1], [2], [0, 3, 7], [4], [6], [5]], [[1, 2], [0], [3], [7], [4, 6], [5]], [[1, 2], [0, 3, 7], [4, 6], [5]]] :=
  of_decide_eq_true checkedBatch800.2.2.2.1

theorem checked804 : fastSearch 3 11 [2, 1, 3, 0, 7, 4, 6, 5] = out804 :=
  of_decide_eq_true checkedBatch800.2.2.2.2

def out805 : List Schedule := []

def out806 : List Schedule := [[[[1], [2, 7], [4], [3], [0, 6], [5]], [[1], [7], [2, 4], [3], [6], [0, 5]], [[1], [7], [4], [2, 3, 6], [5], [0]], [[1, 7], [4], [6], [3], [2, 5], [0]], [[7], [1, 4, 6], [3], [5], [2], [0]], [[7], [6], [4], [1, 3, 5], [2], [0]], [[7], [6], [4, 5], [3], [1, 2], [0]]]]

def out807 : List Schedule := []

def out809 : List Schedule := []

private theorem checkedBatch805 :
    (decide (fastSearch 3 11 [2, 1, 0, 7, 4, 3, 6, 5] = out805) = true) ∧
    (decide (fastSearch 3 11 [1, 2, 7, 4, 3, 0, 6, 5] = out806) = true) ∧
    (decide (fastSearch 3 11 [2, 1, 7, 4, 3, 0, 6, 5] = out807) = true) ∧
    (decide (fastNext 3 [1, 2, 0, 3, 4, 7, 5, 6] = [[[1], [2], [0, 3, 4], [7], [5], [6]],
      [[1, 2], [0], [3], [4, 7], [5], [6]],
      [[1, 2], [0, 3, 4, 7], [5], [6]],
      [[1, 2], [0], [3], [4], [7], [5, 6]],
      [[1, 2], [0, 3, 4], [7], [5, 6]],
      [[1], [2], [0], [3], [4, 7], [5, 6]],
      [[1, 2], [0, 3], [4, 7], [5, 6]],
      [[1, 2], [0], [3, 4, 7], [5, 6]],
      [[1], [2], [0, 3, 4, 7], [5, 6]],
      [[1, 2], [0, 3, 4, 7], [5, 6]]]) = true) ∧
    (decide (fastSearch 3 12 [1, 4, 3, 2, 0, 7, 5, 6] = out809) = true) := by decide +kernel

theorem checked805 : fastSearch 3 11 [2, 1, 0, 7, 4, 3, 6, 5] = out805 :=
  of_decide_eq_true checkedBatch805.1

theorem checked806 : fastSearch 3 11 [1, 2, 7, 4, 3, 0, 6, 5] = out806 :=
  of_decide_eq_true checkedBatch805.2.1

theorem checked807 : fastSearch 3 11 [2, 1, 7, 4, 3, 0, 6, 5] = out807 :=
  of_decide_eq_true checkedBatch805.2.2.1

theorem next808 : fastNext 3 [1, 2, 0, 3, 4, 7, 5, 6] = [[[1], [2], [0, 3, 4], [7], [5], [6]], [[1, 2], [0], [3], [4, 7], [5], [6]], [[1, 2], [0, 3, 4, 7], [5], [6]], [[1, 2], [0], [3], [4], [7], [5, 6]], [[1, 2], [0, 3, 4], [7], [5, 6]], [[1], [2], [0], [3], [4, 7], [5, 6]], [[1, 2], [0, 3], [4, 7], [5, 6]], [[1, 2], [0], [3, 4, 7], [5, 6]], [[1], [2], [0, 3, 4, 7], [5, 6]], [[1, 2], [0, 3, 4, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch805.2.2.2.1

theorem checked809 : fastSearch 3 12 [1, 4, 3, 2, 0, 7, 5, 6] = out809 :=
  of_decide_eq_true checkedBatch805.2.2.2.2

def out810 : List Schedule := [[[[1], [0, 7], [3], [2, 5], [4], [6]], [[1], [7], [0, 3, 5], [2], [4], [6]], [[1, 7], [5], [3], [0], [2, 4], [6]], [[7], [1], [5], [3], [0, 4], [2, 6]], [[7], [1, 5], [3], [4], [0, 6], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [0, 7], [3], [2, 5], [4], [6]], [[1, 7], [0], [3], [5], [2, 4], [6]], [[7], [1], [0, 3, 5], [4], [2], [6]], [[7], [1], [5], [3], [0, 4], [2, 6]], [[7], [1, 5], [3], [4], [0, 6], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [0, 7], [3], [2, 5], [4], [6]], [[1, 7], [0, 3, 5], [2, 4], [6]], [[7], [1], [5], [3], [0, 4], [2, 6]], [[7], [1, 5], [3], [4], [0, 6], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [0, 7], [3], [2, 5], [4], [6]], [[1], [7], [0], [3, 5], [2, 4, 6]], [[1, 7], [0, 5], [3], [6], [4], [2]], [[7], [1], [5], [0, 3, 6], [4], [2]], [[7], [1, 5], [6], [3], [0, 4], [2]], [[7], [5], [1, 6], [3], [4], [0, 2]], [[7], [5], [6], [1, 3, 4], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

def out811 : List Schedule := []

def out813 : List Schedule := []

def out814 : List Schedule := []

private theorem checkedBatch810 :
    (decide (fastSearch 3 11 [1, 0, 7, 3, 2, 5, 4, 6] = out810) = true) ∧
    (decide (fastSearch 3 11 [1, 7, 3, 2, 0, 5, 6, 4] = out811) = true) ∧
    (decide (fastNext 3 [1, 0, 2, 3, 7, 5, 4, 6] = [[[1], [0], [2, 3, 7], [5], [4], [6]],
      [[1], [0, 2], [3], [7], [5], [4, 6]],
      [[1], [0, 2, 3, 7], [5], [4, 6]]]) = true) ∧
    (decide (fastSearch 3 12 [1, 0, 3, 2, 7, 5, 4, 6] = out813) = true) ∧
    (decide (fastSearch 3 12 [1, 3, 2, 0, 7, 5, 4, 6] = out814) = true) := by decide +kernel

theorem checked810 : fastSearch 3 11 [1, 0, 7, 3, 2, 5, 4, 6] = out810 :=
  of_decide_eq_true checkedBatch810.1

theorem checked811 : fastSearch 3 11 [1, 7, 3, 2, 0, 5, 6, 4] = out811 :=
  of_decide_eq_true checkedBatch810.2.1

theorem next812 : fastNext 3 [1, 0, 2, 3, 7, 5, 4, 6] = [[[1], [0], [2, 3, 7], [5], [4], [6]], [[1], [0, 2], [3], [7], [5], [4, 6]], [[1], [0, 2, 3, 7], [5], [4, 6]]] :=
  of_decide_eq_true checkedBatch810.2.2.1

theorem checked813 : fastSearch 3 12 [1, 0, 3, 2, 7, 5, 4, 6] = out813 :=
  of_decide_eq_true checkedBatch810.2.2.2.1

theorem checked814 : fastSearch 3 12 [1, 3, 2, 0, 7, 5, 4, 6] = out814 :=
  of_decide_eq_true checkedBatch810.2.2.2.2

def out815 : List Schedule := []

def out816 : List Schedule := []

def out817 : List Schedule := []

def out819 : List Schedule := [[[[4], [2], [0], [3], [1, 5, 7], [6]], [[4], [2], [0, 3, 7], [5], [1], [6]], [[4], [2, 7], [3], [0, 5], [1], [6]], [[4], [7], [2], [3, 5], [0, 1, 6]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

private theorem checkedBatch815 :
    (decide (fastSearch 3 12 [1, 2, 0, 7, 5, 4, 3, 6] = out815) = true) ∧
    (decide (fastSearch 3 12 [1, 0, 7, 5, 4, 3, 2, 6] = out816) = true) ∧
    (decide (fastSearch 3 12 [1, 7, 5, 4, 3, 2, 0, 6] = out817) = true) ∧
    (decide (fastNext 3 [1, 0, 2, 3, 4, 5, 7, 6] = [[[1], [0], [2, 3, 4], [5], [7], [6]],
      [[1], [0, 2], [3], [4, 5], [7], [6]],
      [[1], [0, 2, 3, 4, 5], [7], [6]],
      [[1], [0, 2], [3], [4], [5, 7], [6]],
      [[1], [0, 2, 3, 4], [5, 7], [6]],
      [[1], [0], [2], [3], [4, 5, 7], [6]],
      [[1], [0], [2, 3], [4, 5, 7], [6]],
      [[1], [0, 2, 3], [4, 5, 7], [6]],
      [[1], [0, 2], [3, 4, 5, 7], [6]],
      [[1], [0], [2, 3, 4, 5, 7], [6]],
      [[1], [0, 2, 3, 4, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 3 11 [4, 2, 0, 3, 1, 5, 7, 6] = out819) = true) := by decide +kernel

theorem checked815 : fastSearch 3 12 [1, 2, 0, 7, 5, 4, 3, 6] = out815 :=
  of_decide_eq_true checkedBatch815.1

theorem checked816 : fastSearch 3 12 [1, 0, 7, 5, 4, 3, 2, 6] = out816 :=
  of_decide_eq_true checkedBatch815.2.1

theorem checked817 : fastSearch 3 12 [1, 7, 5, 4, 3, 2, 0, 6] = out817 :=
  of_decide_eq_true checkedBatch815.2.2.1

theorem next818 : fastNext 3 [1, 0, 2, 3, 4, 5, 7, 6] = [[[1], [0], [2, 3, 4], [5], [7], [6]], [[1], [0, 2], [3], [4, 5], [7], [6]], [[1], [0, 2, 3, 4, 5], [7], [6]], [[1], [0, 2], [3], [4], [5, 7], [6]], [[1], [0, 2, 3, 4], [5, 7], [6]], [[1], [0], [2], [3], [4, 5, 7], [6]], [[1], [0], [2, 3], [4, 5, 7], [6]], [[1], [0, 2, 3], [4, 5, 7], [6]], [[1], [0, 2], [3, 4, 5, 7], [6]], [[1], [0], [2, 3, 4, 5, 7], [6]], [[1], [0, 2, 3, 4, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch815.2.2.2.1

theorem checked819 : fastSearch 3 11 [4, 2, 0, 3, 1, 5, 7, 6] = out819 :=
  of_decide_eq_true checkedBatch815.2.2.2.2

end MarkedDeterminantCoverage3
