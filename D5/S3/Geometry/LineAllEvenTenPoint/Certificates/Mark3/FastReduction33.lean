/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction33
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction33.checked660
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out660 : List Schedule := []

def out661 : List Schedule := []

def out662 : List Schedule := []

def out664 : List Schedule := []

private theorem checkedBatch660 :
    (decide (fastSearch 3 12 [3, 2, 1, 6, 4, 0, 5, 7] = out660) = true) ∧
    (decide (fastSearch 3 12 [3, 2, 1, 4, 0, 6, 7, 5] = out661) = true) ∧
    (decide (fastSearch 3 12 [3, 2, 1, 0, 6, 4, 7, 5] = out662) = true) ∧
    (decide (fastNext 3 [3, 2, 1, 0, 4, 6, 5, 7] = [[[3], [2], [1], [0, 4, 6], [5], [7]],
      [[3], [2], [1], [0, 4], [6], [5, 7]],
      [[3], [2], [1], [0], [4, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 3 10 [6, 4, 1, 3, 0, 2, 5, 7] = out664) = true) := by decide +kernel

theorem checked660 : fastSearch 3 12 [3, 2, 1, 6, 4, 0, 5, 7] = out660 :=
  of_decide_eq_true checkedBatch660.1

theorem checked661 : fastSearch 3 12 [3, 2, 1, 4, 0, 6, 7, 5] = out661 :=
  of_decide_eq_true checkedBatch660.2.1

theorem checked662 : fastSearch 3 12 [3, 2, 1, 0, 6, 4, 7, 5] = out662 :=
  of_decide_eq_true checkedBatch660.2.2.1

theorem next663 : fastNext 3 [3, 2, 1, 0, 4, 6, 5, 7] = [[[3], [2], [1], [0, 4, 6], [5], [7]], [[3], [2], [1], [0, 4], [6], [5, 7]], [[3], [2], [1], [0], [4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch660.2.2.2.1

theorem checked664 : fastSearch 3 10 [6, 4, 1, 3, 0, 2, 5, 7] = out664 :=
  of_decide_eq_true checkedBatch660.2.2.2.2

def out665 : List Schedule := []

def out666 : List Schedule := []

def out667 : List Schedule := []

def out668 : List Schedule := [[[[1, 4], [6], [3], [5], [2], [0, 7]], [[4], [1, 6], [3], [5], [2, 7], [0]], [[4, 6], [1, 3, 5, 7], [2], [0]], [[6], [4, 7], [5], [3], [1, 2], [0]], [[6, 7], [4, 5], [3], [2], [1], [0]]]]

def out669 : List Schedule := []

private theorem checkedBatch665 :
    (decide (fastSearch 3 10 [4, 1, 6, 3, 2, 0, 5, 7] = out665) = true) ∧
    (decide (fastSearch 3 10 [1, 6, 4, 3, 2, 0, 5, 7] = out666) = true) ∧
    (decide (fastSearch 3 10 [1, 6, 4, 3, 0, 5, 2, 7] = out667) = true) ∧
    (decide (fastSearch 3 10 [1, 4, 6, 3, 5, 2, 0, 7] = out668) = true) ∧
    (decide (fastSearch 3 10 [6, 4, 1, 3, 5, 2, 0, 7] = out669) = true) := by decide +kernel

theorem checked665 : fastSearch 3 10 [4, 1, 6, 3, 2, 0, 5, 7] = out665 :=
  of_decide_eq_true checkedBatch665.1

theorem checked666 : fastSearch 3 10 [1, 6, 4, 3, 2, 0, 5, 7] = out666 :=
  of_decide_eq_true checkedBatch665.2.1

theorem checked667 : fastSearch 3 10 [1, 6, 4, 3, 0, 5, 2, 7] = out667 :=
  of_decide_eq_true checkedBatch665.2.2.1

theorem checked668 : fastSearch 3 10 [1, 4, 6, 3, 5, 2, 0, 7] = out668 :=
  of_decide_eq_true checkedBatch665.2.2.2.1

theorem checked669 : fastSearch 3 10 [6, 4, 1, 3, 5, 2, 0, 7] = out669 :=
  of_decide_eq_true checkedBatch665.2.2.2.2

def out670 : List Schedule := []

def out671 : List Schedule := []

def out672 : List Schedule := []

def out673 : List Schedule := []

def out674 : List Schedule := []

private theorem checkedBatch670 :
    (decide (fastSearch 3 10 [1, 6, 4, 3, 0, 2, 7, 5] = out670) = true) ∧
    (decide (fastSearch 3 10 [1, 4, 6, 3, 2, 0, 7, 5] = out671) = true) ∧
    (decide (fastSearch 3 10 [6, 4, 1, 3, 2, 0, 7, 5] = out672) = true) ∧
    (decide (fastSearch 3 10 [6, 4, 1, 3, 0, 7, 5, 2] = out673) = true) ∧
    (decide (fastSearch 3 10 [6, 4, 1, 3, 7, 5, 2, 0] = out674) = true) := by decide +kernel

theorem checked670 : fastSearch 3 10 [1, 6, 4, 3, 0, 2, 7, 5] = out670 :=
  of_decide_eq_true checkedBatch670.1

theorem checked671 : fastSearch 3 10 [1, 4, 6, 3, 2, 0, 7, 5] = out671 :=
  of_decide_eq_true checkedBatch670.2.1

theorem checked672 : fastSearch 3 10 [6, 4, 1, 3, 2, 0, 7, 5] = out672 :=
  of_decide_eq_true checkedBatch670.2.2.1

theorem checked673 : fastSearch 3 10 [6, 4, 1, 3, 0, 7, 5, 2] = out673 :=
  of_decide_eq_true checkedBatch670.2.2.2.1

theorem checked674 : fastSearch 3 10 [6, 4, 1, 3, 7, 5, 2, 0] = out674 :=
  of_decide_eq_true checkedBatch670.2.2.2.2

def out676 : List Schedule := [[[[4], [1, 6], [3], [0, 5], [2], [7]], [[4], [6], [1], [3], [5], [0, 2, 7]], [[4, 6], [1, 3, 5, 7], [2], [0]], [[6], [4, 7], [5], [3], [1, 2], [0]], [[6, 7], [4, 5], [3], [2], [1], [0]]], [[[4], [1, 6], [3], [0, 5], [2], [7]], [[4], [6], [1], [3, 5], [0, 2, 7]], [[4, 6], [1, 5], [3], [7], [2], [0]], [[6], [4], [5], [1, 3, 7], [2], [0]], [[6], [4, 5, 7], [3], [1], [2], [0]], [[6, 7], [5], [4], [3], [1, 2], [0]]], [[[4], [1, 6], [3], [0], [5], [2, 7]], [[4], [6], [1], [3], [0, 5, 7], [2]], [[4], [6], [1, 3, 7], [5], [0], [2]], [[4], [6], [7], [3], [1, 5], [0, 2]], [[4, 6, 7], [3, 5], [1], [2], [0]], [[7], [6], [4, 5], [3], [1, 2], [0]]], [[[4], [1], [6], [3], [0, 5], [2, 7]], [[4], [1, 6], [3], [5], [0, 7], [2]], [[4], [6], [1, 3, 5, 7], [0, 2]], [[4, 6, 7], [5], [3], [1], [2], [0]], [[7], [6], [4, 5], [3], [1, 2], [0]]], [[[4], [1], [6], [3], [0, 5], [2, 7]], [[4], [1, 6], [3], [5], [0, 7], [2]], [[4, 6], [1, 3, 5, 7], [0, 2]], [[6], [4, 7], [5], [3], [1, 2], [0]], [[6, 7], [4, 5], [3], [2], [1], [0]]]]

def out677 : List Schedule := []

def out678 : List Schedule := []

def out679 : List Schedule := [[[[1], [4], [0, 3, 6], [7], [5], [2]], [[1, 4], [6], [3], [0, 7], [5], [2]], [[4], [1, 6], [3], [7], [0, 5], [2]], [[4], [6], [1, 3, 7], [5], [0], [2]], [[4], [6], [7], [3], [1, 5], [0, 2]], [[4, 6, 7], [3, 5], [1], [2], [0]], [[7], [6], [4, 5], [3], [1, 2], [0]]], [[[1, 4], [0, 3, 6, 7], [5], [2]], [[4], [1, 7], [6], [3], [0, 5], [2]], [[4, 7], [1, 6], [3], [5], [0], [2]], [[7], [4], [6], [1, 3, 5], [0], [2]], [[7], [4, 6], [5], [3], [1], [0, 2]], [[7], [6], [4, 5], [3], [1, 2], [0]]], [[[1, 4], [0, 3, 6, 7], [5], [2]], [[4], [1, 7], [6], [3], [0, 5], [2]], [[4, 7], [1, 6], [3], [5], [0], [2]], [[7], [4, 6], [1], [3], [5], [0, 2]], [[7], [6], [4], [1, 3, 5], [2], [0]], [[7], [6], [4, 5], [3], [1, 2], [0]]], [[[1, 4], [0, 3, 6, 7], [5], [2]], [[4], [1, 7], [6], [3], [0, 5], [2]], [[4, 7], [1, 6], [3], [5], [0], [2]], [[7], [4, 6], [1, 3, 5], [0, 2]], [[7], [6], [4, 5], [3], [1, 2], [0]]]]

private theorem checkedBatch675 :
    (decide (fastNext 3 [1, 4, 6, 3, 0, 2, 5, 7] = [[[1, 4, 6], [3], [0], [2], [5], [7]],
      [[1, 4], [6], [3], [0, 2], [5], [7]],
      [[1], [4, 6], [3], [0, 2], [5], [7]],
      [[1, 4], [6], [3], [0], [2, 5], [7]],
      [[1], [4, 6], [3], [0], [2, 5], [7]],
      [[1], [4], [6], [3], [0, 2, 5], [7]],
      [[1, 4, 6], [3], [0, 2, 5], [7]],
      [[1, 4], [6], [3], [0], [2], [5, 7]],
      [[1], [4, 6], [3], [0], [2], [5, 7]],
      [[1], [4], [6], [3], [0, 2], [5, 7]],
      [[1, 4, 6], [3], [0, 2], [5, 7]],
      [[1], [4], [6], [3], [0], [2, 5, 7]],
      [[1, 4, 6], [3], [0], [2, 5, 7]],
      [[1, 4, 6], [3], [0, 2, 5, 7]]]) = true) ∧
    (decide (fastSearch 3 11 [4, 1, 6, 3, 0, 5, 2, 7] = out676) = true) ∧
    (decide (fastSearch 3 11 [4, 1, 0, 3, 6, 2, 7, 5] = out677) = true) ∧
    (decide (fastSearch 3 11 [4, 1, 6, 3, 0, 2, 7, 5] = out678) = true) ∧
    (decide (fastSearch 3 11 [1, 4, 0, 3, 6, 7, 5, 2] = out679) = true) := by decide +kernel

theorem next675 : fastNext 3 [1, 4, 6, 3, 0, 2, 5, 7] = [[[1, 4, 6], [3], [0], [2], [5], [7]], [[1, 4], [6], [3], [0, 2], [5], [7]], [[1], [4, 6], [3], [0, 2], [5], [7]], [[1, 4], [6], [3], [0], [2, 5], [7]], [[1], [4, 6], [3], [0], [2, 5], [7]], [[1], [4], [6], [3], [0, 2, 5], [7]], [[1, 4, 6], [3], [0, 2, 5], [7]], [[1, 4], [6], [3], [0], [2], [5, 7]], [[1], [4, 6], [3], [0], [2], [5, 7]], [[1], [4], [6], [3], [0, 2], [5, 7]], [[1, 4, 6], [3], [0, 2], [5, 7]], [[1], [4], [6], [3], [0], [2, 5, 7]], [[1, 4, 6], [3], [0], [2, 5, 7]], [[1, 4, 6], [3], [0, 2, 5, 7]]] :=
  of_decide_eq_true checkedBatch675.1

theorem checked676 : fastSearch 3 11 [4, 1, 6, 3, 0, 5, 2, 7] = out676 :=
  of_decide_eq_true checkedBatch675.2.1

theorem checked677 : fastSearch 3 11 [4, 1, 0, 3, 6, 2, 7, 5] = out677 :=
  of_decide_eq_true checkedBatch675.2.2.1

theorem checked678 : fastSearch 3 11 [4, 1, 6, 3, 0, 2, 7, 5] = out678 :=
  of_decide_eq_true checkedBatch675.2.2.2.1

theorem checked679 : fastSearch 3 11 [1, 4, 0, 3, 6, 7, 5, 2] = out679 :=
  of_decide_eq_true checkedBatch675.2.2.2.2

end MarkedDeterminantCoverage3
