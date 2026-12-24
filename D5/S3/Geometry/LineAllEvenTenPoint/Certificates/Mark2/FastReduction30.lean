/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction30
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction30.checked600
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out600 : List Schedule := []

def out601 : List Schedule := []

def out604 : List Schedule := []

private theorem checkedBatch600 :
    (decide (fastSearch 2 11 [1, 3, 7, 5, 2, 0, 6, 4] = out600) = true) ∧
    (decide (fastSearch 2 11 [3, 1, 7, 5, 2, 0, 6, 4] = out601) = true) ∧
    (decide (fastNext 2 [1, 3, 0, 2, 5, 7, 4, 6] = [[[1], [3], [0, 2, 5], [7], [4], [6]],
      [[1, 3], [0], [2], [5, 7], [4], [6]],
      [[1, 3], [0, 2, 5, 7], [4], [6]],
      [[1, 3], [0], [2], [5], [7], [4, 6]],
      [[1, 3], [0, 2, 5], [7], [4, 6]],
      [[1], [3], [0], [2], [5, 7], [4, 6]],
      [[1, 3], [0, 2], [5, 7], [4, 6]],
      [[1, 3], [0], [2, 5, 7], [4, 6]],
      [[1], [3], [0, 2, 5, 7], [4, 6]],
      [[1, 3], [0, 2, 5, 7], [4, 6]]]) = true) ∧
    (decide (fastNext 2 [1, 0, 3, 2, 5, 4, 7, 6] = [[[1], [0, 3], [2], [5], [4, 7], [6]]]) = true) ∧
    (decide (fastSearch 2 12 [3, 0, 2, 5, 1, 4, 7, 6] = out604) = true) := by decide +kernel

theorem checked600 : fastSearch 2 11 [1, 3, 7, 5, 2, 0, 6, 4] = out600 :=
  of_decide_eq_true checkedBatch600.1

theorem checked601 : fastSearch 2 11 [3, 1, 7, 5, 2, 0, 6, 4] = out601 :=
  of_decide_eq_true checkedBatch600.2.1

theorem next602 : fastNext 2 [1, 3, 0, 2, 5, 7, 4, 6] = [[[1], [3], [0, 2, 5], [7], [4], [6]], [[1, 3], [0], [2], [5, 7], [4], [6]], [[1, 3], [0, 2, 5, 7], [4], [6]], [[1, 3], [0], [2], [5], [7], [4, 6]], [[1, 3], [0, 2, 5], [7], [4, 6]], [[1], [3], [0], [2], [5, 7], [4, 6]], [[1, 3], [0, 2], [5, 7], [4, 6]], [[1, 3], [0], [2, 5, 7], [4, 6]], [[1], [3], [0, 2, 5, 7], [4, 6]], [[1, 3], [0, 2, 5, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch600.2.2.1

theorem next603 : fastNext 2 [1, 0, 3, 2, 5, 4, 7, 6] = [[[1], [0, 3], [2], [5], [4, 7], [6]]] :=
  of_decide_eq_true checkedBatch600.2.2.2.1

theorem checked604 : fastSearch 2 12 [3, 0, 2, 5, 1, 4, 7, 6] = out604 :=
  of_decide_eq_true checkedBatch600.2.2.2.2

def out605 : List Schedule := []

def out606 : List Schedule := []

def out608 : List Schedule := []

def out609 : List Schedule := []

private theorem checkedBatch605 :
    (decide (fastSearch 2 12 [3, 0, 2, 1, 5, 7, 4, 6] = out605) = true) ∧
    (decide (fastSearch 2 12 [0, 3, 2, 5, 1, 7, 4, 6] = out606) = true) ∧
    (decide (fastNext 2 [0, 3, 2, 1, 5, 4, 7, 6] = [[[0, 3], [2], [1, 5], [4], [7], [6]],
      [[0, 3], [2], [1], [5], [4, 7], [6]],
      [[0], [3], [2], [1, 5], [4, 7], [6]]]) = true) ∧
    (decide (fastSearch 2 13 [3, 2, 1, 0, 5, 4, 7, 6] = out608) = true) ∧
    (decide (fastSearch 2 13 [1, 0, 2, 5, 4, 3, 7, 6] = out609) = true) := by decide +kernel

theorem checked605 : fastSearch 2 12 [3, 0, 2, 1, 5, 7, 4, 6] = out605 :=
  of_decide_eq_true checkedBatch605.1

theorem checked606 : fastSearch 2 12 [0, 3, 2, 5, 1, 7, 4, 6] = out606 :=
  of_decide_eq_true checkedBatch605.2.1

theorem next607 : fastNext 2 [0, 3, 2, 1, 5, 4, 7, 6] = [[[0, 3], [2], [1, 5], [4], [7], [6]], [[0, 3], [2], [1], [5], [4, 7], [6]], [[0], [3], [2], [1, 5], [4, 7], [6]]] :=
  of_decide_eq_true checkedBatch605.2.2.1

theorem checked608 : fastSearch 2 13 [3, 2, 1, 0, 5, 4, 7, 6] = out608 :=
  of_decide_eq_true checkedBatch605.2.2.2.1

theorem checked609 : fastSearch 2 13 [1, 0, 2, 5, 4, 3, 7, 6] = out609 :=
  of_decide_eq_true checkedBatch605.2.2.2.2

def out610 : List Schedule := []

def out611 : List Schedule := []

def out612 : List Schedule := []

def out613 : List Schedule := []

def out614 : List Schedule := []

private theorem checkedBatch610 :
    (decide (fastSearch 2 11 [2, 5, 1, 4, 0, 7, 3, 6] = out610) = true) ∧
    (decide (fastSearch 2 11 [2, 5, 1, 0, 7, 4, 3, 6] = out611) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 5, 7, 4, 0, 3, 6] = out612) = true) ∧
    (decide (fastSearch 2 11 [2, 5, 1, 0, 4, 7, 6, 3] = out613) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 5, 4, 0, 7, 6, 3] = out614) = true) := by decide +kernel

theorem checked610 : fastSearch 2 11 [2, 5, 1, 4, 0, 7, 3, 6] = out610 :=
  of_decide_eq_true checkedBatch610.1

theorem checked611 : fastSearch 2 11 [2, 5, 1, 0, 7, 4, 3, 6] = out611 :=
  of_decide_eq_true checkedBatch610.2.1

theorem checked612 : fastSearch 2 11 [2, 1, 5, 7, 4, 0, 3, 6] = out612 :=
  of_decide_eq_true checkedBatch610.2.2.1

theorem checked613 : fastSearch 2 11 [2, 5, 1, 0, 4, 7, 6, 3] = out613 :=
  of_decide_eq_true checkedBatch610.2.2.2.1

theorem checked614 : fastSearch 2 11 [2, 1, 5, 4, 0, 7, 6, 3] = out614 :=
  of_decide_eq_true checkedBatch610.2.2.2.2

def out615 : List Schedule := []

def out616 : List Schedule := []

def out619 : List Schedule := []

private theorem checkedBatch615 :
    (decide (fastSearch 2 11 [2, 1, 5, 0, 7, 4, 6, 3] = out615) = true) ∧
    (decide (fastSearch 2 11 [2, 5, 1, 7, 4, 0, 6, 3] = out616) = true) ∧
    (decide (fastNext 2 [2, 1, 5, 0, 4, 7, 3, 6] = [[[2], [1, 5], [0, 4], [7], [3], [6]],
      [[2], [1, 5], [0], [4, 7], [3], [6]],
      [[2], [1], [5], [0, 4, 7], [3], [6]],
      [[2], [1, 5], [0], [4], [7], [3, 6]],
      [[2], [1], [5], [0, 4], [7], [3, 6]],
      [[2], [1], [5], [0], [4, 7], [3, 6]],
      [[2], [1, 5], [0, 4, 7], [3, 6]]]) = true) ∧
    (decide (fastNext 2 [2, 1, 0, 5, 4, 3, 7, 6] = [[[2], [1], [0, 5], [4], [3, 7], [6]]]) = true) ∧
    (decide (fastSearch 2 13 [0, 1, 5, 4, 3, 2, 7, 6] = out619) = true) := by decide +kernel

theorem checked615 : fastSearch 2 11 [2, 1, 5, 0, 7, 4, 6, 3] = out615 :=
  of_decide_eq_true checkedBatch615.1

theorem checked616 : fastSearch 2 11 [2, 5, 1, 7, 4, 0, 6, 3] = out616 :=
  of_decide_eq_true checkedBatch615.2.1

theorem next617 : fastNext 2 [2, 1, 5, 0, 4, 7, 3, 6] = [[[2], [1, 5], [0, 4], [7], [3], [6]], [[2], [1, 5], [0], [4, 7], [3], [6]], [[2], [1], [5], [0, 4, 7], [3], [6]], [[2], [1, 5], [0], [4], [7], [3, 6]], [[2], [1], [5], [0, 4], [7], [3, 6]], [[2], [1], [5], [0], [4, 7], [3, 6]], [[2], [1, 5], [0, 4, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch615.2.2.1

theorem next618 : fastNext 2 [2, 1, 0, 5, 4, 3, 7, 6] = [[[2], [1], [0, 5], [4], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch615.2.2.2.1

theorem checked619 : fastSearch 2 13 [0, 1, 5, 4, 3, 2, 7, 6] = out619 :=
  of_decide_eq_true checkedBatch615.2.2.2.2

end MarkedDeterminantCoverage2
