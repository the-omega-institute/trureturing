/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction33
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction33.next660
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out661 : List Schedule := []

def out662 : List Schedule := []

def out663 : List Schedule := []

private theorem checkedBatch660 :
    (decide (fastNext 7 [0, 2, 4, 1, 3, 6, 5, 7] = [[[0, 2, 4], [1], [3], [6], [5], [7]],
      [[0, 2], [4], [1, 3], [6], [5], [7]],
      [[0], [2, 4], [1, 3], [6], [5], [7]],
      [[0, 2], [4], [1], [3, 6], [5], [7]],
      [[0], [2, 4], [1], [3, 6], [5], [7]],
      [[0], [2], [4], [1, 3, 6], [5], [7]],
      [[0, 2, 4], [1, 3, 6], [5], [7]],
      [[0, 2, 4], [1], [3], [6], [5, 7]],
      [[0], [2], [4], [1, 3, 6], [5, 7]],
      [[0, 2, 4], [1, 3, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 1, 6, 4, 5, 3, 7] = out661) = true) ∧
    (decide (fastSearch 7 11 [0, 2, 6, 4, 1, 5, 3, 7] = out662) = true) ∧
    (decide (fastSearch 7 11 [0, 2, 6, 4, 1, 5, 7, 3] = out663) = true) ∧
    (decide (fastNext 7 [0, 2, 1, 4, 6, 5, 3, 7] = [[[0, 2], [1, 4], [6], [5], [3], [7]],
      [[0, 2], [1], [4, 6], [5], [3], [7]],
      [[0], [2], [1, 4, 6], [5], [3], [7]],
      [[0], [2], [1, 4, 6], [5], [3, 7]]]) = true) := by decide +kernel

theorem next660 : fastNext 7 [0, 2, 4, 1, 3, 6, 5, 7] = [[[0, 2, 4], [1], [3], [6], [5], [7]], [[0, 2], [4], [1, 3], [6], [5], [7]], [[0], [2, 4], [1, 3], [6], [5], [7]], [[0, 2], [4], [1], [3, 6], [5], [7]], [[0], [2, 4], [1], [3, 6], [5], [7]], [[0], [2], [4], [1, 3, 6], [5], [7]], [[0, 2, 4], [1, 3, 6], [5], [7]], [[0, 2, 4], [1], [3], [6], [5, 7]], [[0], [2], [4], [1, 3, 6], [5, 7]], [[0, 2, 4], [1, 3, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch660.1

theorem checked661 : fastSearch 7 11 [2, 0, 1, 6, 4, 5, 3, 7] = out661 :=
  of_decide_eq_true checkedBatch660.2.1

theorem checked662 : fastSearch 7 11 [0, 2, 6, 4, 1, 5, 3, 7] = out662 :=
  of_decide_eq_true checkedBatch660.2.2.1

theorem checked663 : fastSearch 7 11 [0, 2, 6, 4, 1, 5, 7, 3] = out663 :=
  of_decide_eq_true checkedBatch660.2.2.2.1

theorem next664 : fastNext 7 [0, 2, 1, 4, 6, 5, 3, 7] = [[[0, 2], [1, 4], [6], [5], [3], [7]], [[0, 2], [1], [4, 6], [5], [3], [7]], [[0], [2], [1, 4, 6], [5], [3], [7]], [[0], [2], [1, 4, 6], [5], [3, 7]]] :=
  of_decide_eq_true checkedBatch660.2.2.2.2

def out665 : List Schedule := []

def out666 : List Schedule := []

def out667 : List Schedule := []

def out668 : List Schedule := []

def out669 : List Schedule := []

private theorem checkedBatch665 :
    (decide (fastSearch 7 12 [2, 0, 4, 1, 6, 5, 3, 7] = out665) = true) ∧
    (decide (fastSearch 7 12 [2, 0, 4, 1, 5, 3, 7, 6] = out666) = true) ∧
    (decide (fastSearch 7 12 [2, 0, 4, 1, 3, 7, 6, 5] = out667) = true) ∧
    (decide (fastSearch 7 12 [2, 0, 1, 4, 7, 6, 5, 3] = out668) = true) ∧
    (decide (fastSearch 7 12 [0, 2, 4, 1, 7, 6, 5, 3] = out669) = true) := by decide +kernel

theorem checked665 : fastSearch 7 12 [2, 0, 4, 1, 6, 5, 3, 7] = out665 :=
  of_decide_eq_true checkedBatch665.1

theorem checked666 : fastSearch 7 12 [2, 0, 4, 1, 5, 3, 7, 6] = out666 :=
  of_decide_eq_true checkedBatch665.2.1

theorem checked667 : fastSearch 7 12 [2, 0, 4, 1, 3, 7, 6, 5] = out667 :=
  of_decide_eq_true checkedBatch665.2.2.1

theorem checked668 : fastSearch 7 12 [2, 0, 1, 4, 7, 6, 5, 3] = out668 :=
  of_decide_eq_true checkedBatch665.2.2.2.1

theorem checked669 : fastSearch 7 12 [0, 2, 4, 1, 7, 6, 5, 3] = out669 :=
  of_decide_eq_true checkedBatch665.2.2.2.2

def out670 : List Schedule := []

def out672 : List Schedule := []

def out673 : List Schedule := []

def out674 : List Schedule := []

private theorem checkedBatch670 :
    (decide (fastSearch 7 12 [2, 0, 4, 1, 7, 6, 5, 3] = out670) = true) ∧
    (decide (fastNext 7 [0, 2, 1, 4, 3, 5, 6, 7] = [[[0, 2], [1, 4], [3], [5], [6], [7]],
      [[0, 2], [1], [4], [3, 5], [6], [7]],
      [[0], [2], [1, 4], [3, 5], [6], [7]],
      [[0, 2], [1], [4], [3], [5, 6], [7]],
      [[0], [2], [1, 4], [3], [5, 6], [7]],
      [[0], [2], [1], [4], [3, 5, 6], [7]],
      [[0, 2], [1, 4], [3, 5, 6], [7]],
      [[0, 2], [1, 4], [3, 5], [6, 7]],
      [[0, 2], [1, 4], [3], [5, 6, 7]],
      [[0, 2], [1], [4], [3, 5, 6, 7]],
      [[0], [2], [1, 4], [3, 5, 6, 7]],
      [[0, 2], [1, 4], [3, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 12 [4, 1, 0, 3, 2, 5, 6, 7] = out672) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 5, 0, 3, 2, 6, 7] = out673) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 0, 5, 3, 6, 2, 7] = out674) = true) := by decide +kernel

theorem checked670 : fastSearch 7 12 [2, 0, 4, 1, 7, 6, 5, 3] = out670 :=
  of_decide_eq_true checkedBatch670.1

theorem next671 : fastNext 7 [0, 2, 1, 4, 3, 5, 6, 7] = [[[0, 2], [1, 4], [3], [5], [6], [7]], [[0, 2], [1], [4], [3, 5], [6], [7]], [[0], [2], [1, 4], [3, 5], [6], [7]], [[0, 2], [1], [4], [3], [5, 6], [7]], [[0], [2], [1, 4], [3], [5, 6], [7]], [[0], [2], [1], [4], [3, 5, 6], [7]], [[0, 2], [1, 4], [3, 5, 6], [7]], [[0, 2], [1, 4], [3, 5], [6, 7]], [[0, 2], [1, 4], [3], [5, 6, 7]], [[0, 2], [1], [4], [3, 5, 6, 7]], [[0], [2], [1, 4], [3, 5, 6, 7]], [[0, 2], [1, 4], [3, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch670.2.1

theorem checked672 : fastSearch 7 12 [4, 1, 0, 3, 2, 5, 6, 7] = out672 :=
  of_decide_eq_true checkedBatch670.2.2.1

theorem checked673 : fastSearch 7 10 [4, 1, 5, 0, 3, 2, 6, 7] = out673 :=
  of_decide_eq_true checkedBatch670.2.2.2.1

theorem checked674 : fastSearch 7 10 [4, 1, 0, 5, 3, 6, 2, 7] = out674 :=
  of_decide_eq_true checkedBatch670.2.2.2.2

def out675 : List Schedule := []

def out676 : List Schedule := []

def out678 : List Schedule := []

def out679 : List Schedule := []

private theorem checkedBatch675 :
    (decide (fastSearch 7 10 [1, 4, 5, 0, 3, 6, 2, 7] = out675) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 5, 0, 3, 7, 6, 2] = out676) = true) ∧
    (decide (fastNext 7 [1, 4, 0, 5, 3, 2, 6, 7] = [[[1, 4], [0, 5], [3], [2], [6], [7]],
      [[1, 4], [0], [5], [3], [2, 6], [7]],
      [[1], [4], [0, 5], [3], [2, 6], [7]],
      [[1, 4], [0, 5], [3], [2, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 3, 0, 5, 6, 2, 7] = out678) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 5, 3, 0, 6, 2, 7] = out679) = true) := by decide +kernel

theorem checked675 : fastSearch 7 10 [1, 4, 5, 0, 3, 6, 2, 7] = out675 :=
  of_decide_eq_true checkedBatch675.1

theorem checked676 : fastSearch 7 10 [4, 1, 5, 0, 3, 7, 6, 2] = out676 :=
  of_decide_eq_true checkedBatch675.2.1

theorem next677 : fastNext 7 [1, 4, 0, 5, 3, 2, 6, 7] = [[[1, 4], [0, 5], [3], [2], [6], [7]], [[1, 4], [0], [5], [3], [2, 6], [7]], [[1], [4], [0, 5], [3], [2, 6], [7]], [[1, 4], [0, 5], [3], [2, 6, 7]]] :=
  of_decide_eq_true checkedBatch675.2.2.1

theorem checked678 : fastSearch 7 10 [4, 1, 3, 0, 5, 6, 2, 7] = out678 :=
  of_decide_eq_true checkedBatch675.2.2.2.1

theorem checked679 : fastSearch 7 10 [1, 4, 5, 3, 0, 6, 2, 7] = out679 :=
  of_decide_eq_true checkedBatch675.2.2.2.2

end MarkedDeterminantCoverage7
