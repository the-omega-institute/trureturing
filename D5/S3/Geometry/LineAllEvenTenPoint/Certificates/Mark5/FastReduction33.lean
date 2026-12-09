/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction33
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction33.checked660
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out660 : List Schedule := []

def out661 : List Schedule := []

def out662 : List Schedule := []

def out663 : List Schedule := []

def out664 : List Schedule := []

private theorem checkedBatch660 :
    (decide (fastSearch 5 11 [4, 1, 0, 7, 3, 2, 6, 5] = out660) = true) ∧
    (decide (fastSearch 5 11 [1, 4, 7, 3, 0, 2, 6, 5] = out661) = true) ∧
    (decide (fastSearch 5 11 [4, 1, 0, 3, 7, 6, 2, 5] = out662) = true) ∧
    (decide (fastSearch 5 11 [1, 4, 3, 0, 7, 6, 2, 5] = out663) = true) ∧
    (decide (fastSearch 5 11 [1, 4, 0, 7, 3, 6, 2, 5] = out664) = true) := by decide +kernel

theorem checked660 : fastSearch 5 11 [4, 1, 0, 7, 3, 2, 6, 5] = out660 :=
  of_decide_eq_true checkedBatch660.1

theorem checked661 : fastSearch 5 11 [1, 4, 7, 3, 0, 2, 6, 5] = out661 :=
  of_decide_eq_true checkedBatch660.2.1

theorem checked662 : fastSearch 5 11 [4, 1, 0, 3, 7, 6, 2, 5] = out662 :=
  of_decide_eq_true checkedBatch660.2.2.1

theorem checked663 : fastSearch 5 11 [1, 4, 3, 0, 7, 6, 2, 5] = out663 :=
  of_decide_eq_true checkedBatch660.2.2.2.1

theorem checked664 : fastSearch 5 11 [1, 4, 0, 7, 3, 6, 2, 5] = out664 :=
  of_decide_eq_true checkedBatch660.2.2.2.2

def out665 : List Schedule := []

def out668 : List Schedule := []

def out669 : List Schedule := []

private theorem checkedBatch665 :
    (decide (fastSearch 5 11 [4, 1, 7, 3, 0, 6, 2, 5] = out665) = true) ∧
    (decide (fastNext 5 [1, 4, 0, 3, 7, 2, 6, 5] = [[[1, 4], [0, 3], [7], [2], [6], [5]],
      [[1, 4], [0], [3, 7], [2], [6], [5]],
      [[1], [4], [0, 3, 7], [2], [6], [5]],
      [[1, 4], [0], [3], [7], [2, 6], [5]],
      [[1], [4], [0, 3], [7], [2, 6], [5]],
      [[1], [4], [0], [3, 7], [2, 6], [5]],
      [[1, 4], [0, 3, 7], [2, 6], [5]]]) = true) ∧
    (decide (fastNext 5 [1, 0, 4, 3, 2, 7, 6, 5] = [[[1], [0, 4], [3], [2, 7], [6], [5]]]) = true) ∧
    (decide (fastSearch 5 13 [0, 4, 3, 2, 1, 7, 6, 5] = out668) = true) ∧
    (decide (fastSearch 5 13 [4, 3, 2, 1, 0, 7, 6, 5] = out669) = true) := by decide +kernel

theorem checked665 : fastSearch 5 11 [4, 1, 7, 3, 0, 6, 2, 5] = out665 :=
  of_decide_eq_true checkedBatch665.1

theorem next666 : fastNext 5 [1, 4, 0, 3, 7, 2, 6, 5] = [[[1, 4], [0, 3], [7], [2], [6], [5]], [[1, 4], [0], [3, 7], [2], [6], [5]], [[1], [4], [0, 3, 7], [2], [6], [5]], [[1, 4], [0], [3], [7], [2, 6], [5]], [[1], [4], [0, 3], [7], [2, 6], [5]], [[1], [4], [0], [3, 7], [2, 6], [5]], [[1, 4], [0, 3, 7], [2, 6], [5]]] :=
  of_decide_eq_true checkedBatch665.2.1

theorem next667 : fastNext 5 [1, 0, 4, 3, 2, 7, 6, 5] = [[[1], [0, 4], [3], [2, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch665.2.2.1

theorem checked668 : fastSearch 5 13 [0, 4, 3, 2, 1, 7, 6, 5] = out668 :=
  of_decide_eq_true checkedBatch665.2.2.2.1

theorem checked669 : fastSearch 5 13 [4, 3, 2, 1, 0, 7, 6, 5] = out669 :=
  of_decide_eq_true checkedBatch665.2.2.2.2

def out670 : List Schedule := []

def out671 : List Schedule := []

def out672 : List Schedule := []

def out673 : List Schedule := []

def out674 : List Schedule := []

private theorem checkedBatch670 :
    (decide (fastSearch 5 13 [1, 0, 2, 3, 7, 6, 5, 4] = out670) = true) ∧
    (decide (fastSearch 5 13 [0, 2, 1, 3, 7, 6, 5, 4] = out671) = true) ∧
    (decide (fastSearch 5 13 [2, 1, 0, 3, 7, 6, 5, 4] = out672) = true) ∧
    (decide (fastSearch 5 13 [0, 1, 3, 2, 7, 6, 5, 4] = out673) = true) ∧
    (decide (fastSearch 5 13 [1, 0, 3, 2, 7, 6, 5, 4] = out674) = true) := by decide +kernel

theorem checked670 : fastSearch 5 13 [1, 0, 2, 3, 7, 6, 5, 4] = out670 :=
  of_decide_eq_true checkedBatch670.1

theorem checked671 : fastSearch 5 13 [0, 2, 1, 3, 7, 6, 5, 4] = out671 :=
  of_decide_eq_true checkedBatch670.2.1

theorem checked672 : fastSearch 5 13 [2, 1, 0, 3, 7, 6, 5, 4] = out672 :=
  of_decide_eq_true checkedBatch670.2.2.1

theorem checked673 : fastSearch 5 13 [0, 1, 3, 2, 7, 6, 5, 4] = out673 :=
  of_decide_eq_true checkedBatch670.2.2.2.1

theorem checked674 : fastSearch 5 13 [1, 0, 3, 2, 7, 6, 5, 4] = out674 :=
  of_decide_eq_true checkedBatch670.2.2.2.2

def out675 : List Schedule := []

def out676 : List Schedule := []

def out677 : List Schedule := []

def out678 : List Schedule := []

def out679 : List Schedule := []

private theorem checkedBatch675 :
    (decide (fastSearch 5 13 [0, 3, 2, 1, 7, 6, 5, 4] = out675) = true) ∧
    (decide (fastSearch 5 13 [3, 2, 1, 0, 7, 6, 5, 4] = out676) = true) ∧
    (decide (fastSearch 5 13 [0, 1, 2, 7, 6, 5, 4, 3] = out677) = true) ∧
    (decide (fastSearch 5 13 [1, 0, 2, 7, 6, 5, 4, 3] = out678) = true) ∧
    (decide (fastSearch 5 13 [0, 2, 1, 7, 6, 5, 4, 3] = out679) = true) := by decide +kernel

theorem checked675 : fastSearch 5 13 [0, 3, 2, 1, 7, 6, 5, 4] = out675 :=
  of_decide_eq_true checkedBatch675.1

theorem checked676 : fastSearch 5 13 [3, 2, 1, 0, 7, 6, 5, 4] = out676 :=
  of_decide_eq_true checkedBatch675.2.1

theorem checked677 : fastSearch 5 13 [0, 1, 2, 7, 6, 5, 4, 3] = out677 :=
  of_decide_eq_true checkedBatch675.2.2.1

theorem checked678 : fastSearch 5 13 [1, 0, 2, 7, 6, 5, 4, 3] = out678 :=
  of_decide_eq_true checkedBatch675.2.2.2.1

theorem checked679 : fastSearch 5 13 [0, 2, 1, 7, 6, 5, 4, 3] = out679 :=
  of_decide_eq_true checkedBatch675.2.2.2.2

end MarkedDeterminantCoverage5
