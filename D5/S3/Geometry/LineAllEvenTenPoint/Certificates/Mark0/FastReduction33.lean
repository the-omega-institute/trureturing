/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction33
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction33.checked660
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out660 : List Schedule := []

def out661 : List Schedule := []

def out662 : List Schedule := []

def out663 : List Schedule := []

def out664 : List Schedule := []

private theorem checkedBatch660 :
    (decide (fastSearch 0 10 [0, 2, 5, 7, 4, 1, 3, 6] = out660) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 5, 7, 4, 1, 3, 6] = out661) = true) ∧
    (decide (fastSearch 0 10 [5, 2, 0, 7, 4, 1, 3, 6] = out662) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 2, 1, 4, 7, 6, 3] = out663) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 5, 4, 1, 7, 6, 3] = out664) = true) := by decide +kernel

theorem checked660 : fastSearch 0 10 [0, 2, 5, 7, 4, 1, 3, 6] = out660 :=
  of_decide_eq_true checkedBatch660.1

theorem checked661 : fastSearch 0 10 [2, 0, 5, 7, 4, 1, 3, 6] = out661 :=
  of_decide_eq_true checkedBatch660.2.1

theorem checked662 : fastSearch 0 10 [5, 2, 0, 7, 4, 1, 3, 6] = out662 :=
  of_decide_eq_true checkedBatch660.2.2.1

theorem checked663 : fastSearch 0 10 [0, 5, 2, 1, 4, 7, 6, 3] = out663 :=
  of_decide_eq_true checkedBatch660.2.2.2.1

theorem checked664 : fastSearch 0 10 [0, 2, 5, 4, 1, 7, 6, 3] = out664 :=
  of_decide_eq_true checkedBatch660.2.2.2.2

def out665 : List Schedule := []

def out666 : List Schedule := []

def out667 : List Schedule := []

def out668 : List Schedule := []

def out669 : List Schedule := []

private theorem checkedBatch665 :
    (decide (fastSearch 0 10 [5, 2, 0, 4, 1, 7, 6, 3] = out665) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 5, 1, 7, 4, 6, 3] = out666) = true) ∧
    (decide (fastSearch 0 10 [5, 2, 0, 1, 7, 4, 6, 3] = out667) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 2, 7, 4, 1, 6, 3] = out668) = true) ∧
    (decide (fastSearch 0 10 [5, 2, 0, 7, 4, 1, 6, 3] = out669) = true) := by decide +kernel

theorem checked665 : fastSearch 0 10 [5, 2, 0, 4, 1, 7, 6, 3] = out665 :=
  of_decide_eq_true checkedBatch665.1

theorem checked666 : fastSearch 0 10 [0, 2, 5, 1, 7, 4, 6, 3] = out666 :=
  of_decide_eq_true checkedBatch665.2.1

theorem checked667 : fastSearch 0 10 [5, 2, 0, 1, 7, 4, 6, 3] = out667 :=
  of_decide_eq_true checkedBatch665.2.2.1

theorem checked668 : fastSearch 0 10 [0, 5, 2, 7, 4, 1, 6, 3] = out668 :=
  of_decide_eq_true checkedBatch665.2.2.2.1

theorem checked669 : fastSearch 0 10 [5, 2, 0, 7, 4, 1, 6, 3] = out669 :=
  of_decide_eq_true checkedBatch665.2.2.2.2

def out672 : List Schedule := []

def out673 : List Schedule := []

def out674 : List Schedule := []

private theorem checkedBatch670 :
    (decide (fastNext 0 [0, 2, 5, 1, 4, 7, 3, 6] = [[[0], [2, 5], [1, 4], [7], [3], [6]],
      [[0], [2, 5], [1], [4, 7], [3], [6]],
      [[0], [2], [5], [1, 4, 7], [3], [6]],
      [[0, 2], [5], [1, 4, 7], [3], [6]],
      [[0, 2, 5], [1, 4, 7], [3], [6]],
      [[0], [2, 5], [1], [4], [7], [3, 6]],
      [[0], [2], [5], [1, 4], [7], [3, 6]],
      [[0, 2, 5], [1, 4], [7], [3, 6]],
      [[0], [2], [5], [1], [4, 7], [3, 6]],
      [[0, 2, 5], [1], [4, 7], [3, 6]],
      [[0], [2, 5], [1, 4, 7], [3, 6]],
      [[0, 2, 5], [1, 4, 7], [3, 6]]]) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 5, 4, 3, 7, 6] = [[[0], [2], [1, 5], [4], [3, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 5, 1, 4, 2, 3, 7, 6] = out672) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 4, 2, 1, 7, 3, 6] = out673) = true) ∧
    (decide (fastSearch 0 10 [5, 0, 4, 2, 1, 7, 3, 6] = out674) = true) := by decide +kernel

theorem next670 : fastNext 0 [0, 2, 5, 1, 4, 7, 3, 6] = [[[0], [2, 5], [1, 4], [7], [3], [6]], [[0], [2, 5], [1], [4, 7], [3], [6]], [[0], [2], [5], [1, 4, 7], [3], [6]], [[0, 2], [5], [1, 4, 7], [3], [6]], [[0, 2, 5], [1, 4, 7], [3], [6]], [[0], [2, 5], [1], [4], [7], [3, 6]], [[0], [2], [5], [1, 4], [7], [3, 6]], [[0, 2, 5], [1, 4], [7], [3, 6]], [[0], [2], [5], [1], [4, 7], [3, 6]], [[0, 2, 5], [1], [4, 7], [3, 6]], [[0], [2, 5], [1, 4, 7], [3, 6]], [[0, 2, 5], [1, 4, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch670.1

theorem next671 : fastNext 0 [0, 2, 1, 5, 4, 3, 7, 6] = [[[0], [2], [1, 5], [4], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch670.2.1

theorem checked672 : fastSearch 0 11 [0, 5, 1, 4, 2, 3, 7, 6] = out672 :=
  of_decide_eq_true checkedBatch670.2.2.1

theorem checked673 : fastSearch 0 10 [0, 5, 4, 2, 1, 7, 3, 6] = out673 :=
  of_decide_eq_true checkedBatch670.2.2.2.1

theorem checked674 : fastSearch 0 10 [5, 0, 4, 2, 1, 7, 3, 6] = out674 :=
  of_decide_eq_true checkedBatch670.2.2.2.2

def out675 : List Schedule := []

def out676 : List Schedule := []

def out677 : List Schedule := []

def out678 : List Schedule := []

def out679 : List Schedule := []

private theorem checkedBatch675 :
    (decide (fastSearch 0 10 [0, 5, 1, 7, 4, 2, 3, 6] = out675) = true) ∧
    (decide (fastSearch 0 10 [5, 0, 1, 7, 4, 2, 3, 6] = out676) = true) ∧
    (decide (fastSearch 0 10 [5, 0, 7, 4, 2, 1, 3, 6] = out677) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 1, 4, 2, 7, 6, 3] = out678) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 1, 2, 7, 4, 6, 3] = out679) = true) := by decide +kernel

theorem checked675 : fastSearch 0 10 [0, 5, 1, 7, 4, 2, 3, 6] = out675 :=
  of_decide_eq_true checkedBatch675.1

theorem checked676 : fastSearch 0 10 [5, 0, 1, 7, 4, 2, 3, 6] = out676 :=
  of_decide_eq_true checkedBatch675.2.1

theorem checked677 : fastSearch 0 10 [5, 0, 7, 4, 2, 1, 3, 6] = out677 :=
  of_decide_eq_true checkedBatch675.2.2.1

theorem checked678 : fastSearch 0 10 [0, 5, 1, 4, 2, 7, 6, 3] = out678 :=
  of_decide_eq_true checkedBatch675.2.2.2.1

theorem checked679 : fastSearch 0 10 [0, 5, 1, 2, 7, 4, 6, 3] = out679 :=
  of_decide_eq_true checkedBatch675.2.2.2.2

end MarkedDeterminantCoverage0
