/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction30
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction30.checked600
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out600 : List Schedule := []

def out601 : List Schedule := []

def out603 : List Schedule := []

def out604 : List Schedule := []

private theorem checkedBatch600 :
    (decide (fastSearch 6 11 [0, 4, 1, 5, 3, 7, 2, 6] = out600) = true) ∧
    (decide (fastSearch 6 11 [4, 0, 5, 3, 1, 7, 2, 6] = out601) = true) ∧
    (decide (fastNext 6 [0, 4, 1, 3, 5, 2, 7, 6] = [[[0, 4], [1, 3], [5], [2], [7], [6]],
      [[0, 4], [1], [3, 5], [2], [7], [6]],
      [[0], [4], [1, 3, 5], [2], [7], [6]],
      [[0, 4], [1], [3], [5], [2, 7], [6]],
      [[0], [4], [1, 3], [5], [2, 7], [6]],
      [[0], [4], [1], [3, 5], [2, 7], [6]],
      [[0, 4], [1, 3, 5], [2, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 10 [4, 1, 3, 0, 7, 2, 5, 6] = out603) = true) ∧
    (decide (fastSearch 6 10 [4, 1, 0, 7, 3, 2, 5, 6] = out604) = true) := by decide +kernel

theorem checked600 : fastSearch 6 11 [0, 4, 1, 5, 3, 7, 2, 6] = out600 :=
  of_decide_eq_true checkedBatch600.1

theorem checked601 : fastSearch 6 11 [4, 0, 5, 3, 1, 7, 2, 6] = out601 :=
  of_decide_eq_true checkedBatch600.2.1

theorem next602 : fastNext 6 [0, 4, 1, 3, 5, 2, 7, 6] = [[[0, 4], [1, 3], [5], [2], [7], [6]], [[0, 4], [1], [3, 5], [2], [7], [6]], [[0], [4], [1, 3, 5], [2], [7], [6]], [[0, 4], [1], [3], [5], [2, 7], [6]], [[0], [4], [1, 3], [5], [2, 7], [6]], [[0], [4], [1], [3, 5], [2, 7], [6]], [[0, 4], [1, 3, 5], [2, 7], [6]]] :=
  of_decide_eq_true checkedBatch600.2.2.1

theorem checked603 : fastSearch 6 10 [4, 1, 3, 0, 7, 2, 5, 6] = out603 :=
  of_decide_eq_true checkedBatch600.2.2.2.1

theorem checked604 : fastSearch 6 10 [4, 1, 0, 7, 3, 2, 5, 6] = out604 :=
  of_decide_eq_true checkedBatch600.2.2.2.2

def out605 : List Schedule := []

def out606 : List Schedule := []

def out607 : List Schedule := []

def out608 : List Schedule := []

def out609 : List Schedule := []

private theorem checkedBatch605 :
    (decide (fastSearch 6 10 [1, 4, 7, 3, 0, 2, 5, 6] = out605) = true) ∧
    (decide (fastSearch 6 10 [1, 4, 0, 7, 3, 5, 2, 6] = out606) = true) ∧
    (decide (fastSearch 6 10 [4, 1, 7, 3, 0, 5, 2, 6] = out607) = true) ∧
    (decide (fastSearch 6 10 [1, 4, 7, 3, 0, 2, 6, 5] = out608) = true) ∧
    (decide (fastSearch 6 10 [4, 1, 3, 0, 7, 6, 5, 2] = out609) = true) := by decide +kernel

theorem checked605 : fastSearch 6 10 [1, 4, 7, 3, 0, 2, 5, 6] = out605 :=
  of_decide_eq_true checkedBatch605.1

theorem checked606 : fastSearch 6 10 [1, 4, 0, 7, 3, 5, 2, 6] = out606 :=
  of_decide_eq_true checkedBatch605.2.1

theorem checked607 : fastSearch 6 10 [4, 1, 7, 3, 0, 5, 2, 6] = out607 :=
  of_decide_eq_true checkedBatch605.2.2.1

theorem checked608 : fastSearch 6 10 [1, 4, 7, 3, 0, 2, 6, 5] = out608 :=
  of_decide_eq_true checkedBatch605.2.2.2.1

theorem checked609 : fastSearch 6 10 [4, 1, 3, 0, 7, 6, 5, 2] = out609 :=
  of_decide_eq_true checkedBatch605.2.2.2.2

def out610 : List Schedule := []

def out611 : List Schedule := []

def out612 : List Schedule := []

private theorem checkedBatch610 :
    (decide (fastSearch 6 10 [4, 1, 0, 7, 3, 6, 5, 2] = out610) = true) ∧
    (decide (fastSearch 6 10 [1, 4, 7, 3, 0, 6, 5, 2] = out611) = true) ∧
    (decide (fastSearch 6 10 [4, 1, 7, 3, 0, 6, 5, 2] = out612) = true) ∧
    (decide (fastNext 6 [1, 4, 0, 3, 7, 2, 5, 6] = [[[1, 4], [0, 3], [7], [2], [5], [6]],
      [[1, 4], [0], [3, 7], [2], [5], [6]],
      [[1], [4], [0, 3, 7], [2], [5], [6]],
      [[1, 4], [0], [3], [7], [2, 5], [6]],
      [[1], [4], [0, 3], [7], [2, 5], [6]],
      [[1], [4], [0], [3, 7], [2, 5], [6]],
      [[1, 4], [0, 3, 7], [2, 5], [6]],
      [[1], [4], [0, 3, 7], [2], [5, 6]],
      [[1, 4], [0, 3], [7], [2, 5, 6]],
      [[1, 4], [0], [3, 7], [2, 5, 6]],
      [[1], [4], [0, 3, 7], [2, 5, 6]],
      [[1, 4], [0, 3, 7], [2, 5, 6]]]) = true) ∧
    (decide (fastNext 6 [1, 0, 4, 3, 2, 7, 5, 6] = [[[1], [0, 4], [3], [2, 7], [5], [6]]]) = true) := by decide +kernel

theorem checked610 : fastSearch 6 10 [4, 1, 0, 7, 3, 6, 5, 2] = out610 :=
  of_decide_eq_true checkedBatch610.1

theorem checked611 : fastSearch 6 10 [1, 4, 7, 3, 0, 6, 5, 2] = out611 :=
  of_decide_eq_true checkedBatch610.2.1

theorem checked612 : fastSearch 6 10 [4, 1, 7, 3, 0, 6, 5, 2] = out612 :=
  of_decide_eq_true checkedBatch610.2.2.1

theorem next613 : fastNext 6 [1, 4, 0, 3, 7, 2, 5, 6] = [[[1, 4], [0, 3], [7], [2], [5], [6]], [[1, 4], [0], [3, 7], [2], [5], [6]], [[1], [4], [0, 3, 7], [2], [5], [6]], [[1, 4], [0], [3], [7], [2, 5], [6]], [[1], [4], [0, 3], [7], [2, 5], [6]], [[1], [4], [0], [3, 7], [2, 5], [6]], [[1, 4], [0, 3, 7], [2, 5], [6]], [[1], [4], [0, 3, 7], [2], [5, 6]], [[1, 4], [0, 3], [7], [2, 5, 6]], [[1, 4], [0], [3, 7], [2, 5, 6]], [[1], [4], [0, 3, 7], [2, 5, 6]], [[1, 4], [0, 3, 7], [2, 5, 6]]] :=
  of_decide_eq_true checkedBatch610.2.2.2.1

theorem next614 : fastNext 6 [1, 0, 4, 3, 2, 7, 5, 6] = [[[1], [0, 4], [3], [2, 7], [5], [6]]] :=
  of_decide_eq_true checkedBatch610.2.2.2.2

def out615 : List Schedule := []

def out616 : List Schedule := []

def out617 : List Schedule := []

def out618 : List Schedule := []

def out619 : List Schedule := []

private theorem checkedBatch615 :
    (decide (fastSearch 6 11 [4, 0, 3, 1, 2, 7, 5, 6] = out615) = true) ∧
    (decide (fastSearch 6 11 [4, 0, 1, 3, 7, 2, 5, 6] = out616) = true) ∧
    (decide (fastSearch 6 10 [4, 0, 3, 7, 1, 2, 5, 6] = out617) = true) ∧
    (decide (fastSearch 6 10 [4, 0, 3, 1, 7, 5, 2, 6] = out618) = true) ∧
    (decide (fastSearch 6 10 [0, 4, 3, 7, 1, 5, 2, 6] = out619) = true) := by decide +kernel

theorem checked615 : fastSearch 6 11 [4, 0, 3, 1, 2, 7, 5, 6] = out615 :=
  of_decide_eq_true checkedBatch615.1

theorem checked616 : fastSearch 6 11 [4, 0, 1, 3, 7, 2, 5, 6] = out616 :=
  of_decide_eq_true checkedBatch615.2.1

theorem checked617 : fastSearch 6 10 [4, 0, 3, 7, 1, 2, 5, 6] = out617 :=
  of_decide_eq_true checkedBatch615.2.2.1

theorem checked618 : fastSearch 6 10 [4, 0, 3, 1, 7, 5, 2, 6] = out618 :=
  of_decide_eq_true checkedBatch615.2.2.2.1

theorem checked619 : fastSearch 6 10 [0, 4, 3, 7, 1, 5, 2, 6] = out619 :=
  of_decide_eq_true checkedBatch615.2.2.2.2

end MarkedDeterminantCoverage6
