/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction30
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction30.checked600
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out600 : List Schedule := []

def out601 : List Schedule := []

def out602 : List Schedule := []

def out604 : List Schedule := []

private theorem checkedBatch600 :
    (decide (fastSearch 7 9 [2, 4, 0, 6, 5, 7, 3, 1] = out600) = true) ∧
    (decide (fastSearch 7 9 [2, 0, 6, 5, 4, 7, 3, 1] = out601) = true) ∧
    (decide (fastSearch 7 9 [2, 6, 5, 4, 0, 7, 3, 1] = out602) = true) ∧
    (decide (fastNext 7 [2, 0, 4, 5, 6, 1, 3, 7] = [[[2], [0, 4, 5], [6], [1], [3], [7]],
      [[2], [0, 4], [5, 6], [1], [3], [7]],
      [[2], [0], [4, 5, 6], [1], [3], [7]],
      [[2], [0, 4], [5], [6], [1, 3], [7]],
      [[2], [0], [4, 5], [6], [1, 3], [7]],
      [[2], [0], [4], [5, 6], [1, 3], [7]],
      [[2], [0, 4, 5], [6], [1], [3, 7]],
      [[2], [0], [4, 5, 6], [1], [3, 7]],
      [[2], [0, 4, 5, 6], [1], [3, 7]],
      [[2], [0, 4, 5], [6], [1, 3, 7]],
      [[2], [0, 4], [5, 6], [1, 3, 7]],
      [[2], [0], [4, 5, 6], [1, 3, 7]],
      [[2], [0, 4, 5, 6], [1, 3, 7]]]) = true) ∧
    (decide (fastSearch 7 9 [4, 0, 5, 2, 6, 1, 3, 7] = out604) = true) := by decide +kernel

theorem checked600 : fastSearch 7 9 [2, 4, 0, 6, 5, 7, 3, 1] = out600 :=
  of_decide_eq_true checkedBatch600.1

theorem checked601 : fastSearch 7 9 [2, 0, 6, 5, 4, 7, 3, 1] = out601 :=
  of_decide_eq_true checkedBatch600.2.1

theorem checked602 : fastSearch 7 9 [2, 6, 5, 4, 0, 7, 3, 1] = out602 :=
  of_decide_eq_true checkedBatch600.2.2.1

theorem next603 : fastNext 7 [2, 0, 4, 5, 6, 1, 3, 7] = [[[2], [0, 4, 5], [6], [1], [3], [7]], [[2], [0, 4], [5, 6], [1], [3], [7]], [[2], [0], [4, 5, 6], [1], [3], [7]], [[2], [0, 4], [5], [6], [1, 3], [7]], [[2], [0], [4, 5], [6], [1, 3], [7]], [[2], [0], [4], [5, 6], [1, 3], [7]], [[2], [0, 4, 5], [6], [1], [3, 7]], [[2], [0], [4, 5, 6], [1], [3, 7]], [[2], [0, 4, 5, 6], [1], [3, 7]], [[2], [0, 4, 5], [6], [1, 3, 7]], [[2], [0, 4], [5, 6], [1, 3, 7]], [[2], [0], [4, 5, 6], [1, 3, 7]], [[2], [0, 4, 5, 6], [1, 3, 7]]] :=
  of_decide_eq_true checkedBatch600.2.2.2.1

theorem checked604 : fastSearch 7 9 [4, 0, 5, 2, 6, 1, 3, 7] = out604 :=
  of_decide_eq_true checkedBatch600.2.2.2.2

def out605 : List Schedule := []

def out606 : List Schedule := []

def out607 : List Schedule := []

def out608 : List Schedule := []

def out609 : List Schedule := []

private theorem checkedBatch605 :
    (decide (fastSearch 7 9 [4, 0, 2, 6, 5, 1, 3, 7] = out605) = true) ∧
    (decide (fastSearch 7 9 [0, 4, 6, 5, 2, 1, 3, 7] = out606) = true) ∧
    (decide (fastSearch 7 9 [4, 0, 2, 5, 6, 3, 1, 7] = out607) = true) ∧
    (decide (fastSearch 7 9 [0, 4, 5, 2, 6, 3, 1, 7] = out608) = true) ∧
    (decide (fastSearch 7 9 [0, 4, 2, 6, 5, 3, 1, 7] = out609) = true) := by decide +kernel

theorem checked605 : fastSearch 7 9 [4, 0, 2, 6, 5, 1, 3, 7] = out605 :=
  of_decide_eq_true checkedBatch605.1

theorem checked606 : fastSearch 7 9 [0, 4, 6, 5, 2, 1, 3, 7] = out606 :=
  of_decide_eq_true checkedBatch605.2.1

theorem checked607 : fastSearch 7 9 [4, 0, 2, 5, 6, 3, 1, 7] = out607 :=
  of_decide_eq_true checkedBatch605.2.2.1

theorem checked608 : fastSearch 7 9 [0, 4, 5, 2, 6, 3, 1, 7] = out608 :=
  of_decide_eq_true checkedBatch605.2.2.2.1

theorem checked609 : fastSearch 7 9 [0, 4, 2, 6, 5, 3, 1, 7] = out609 :=
  of_decide_eq_true checkedBatch605.2.2.2.2

def out610 : List Schedule := []

def out611 : List Schedule := []

def out612 : List Schedule := []

def out613 : List Schedule := []

def out614 : List Schedule := []

private theorem checkedBatch610 :
    (decide (fastSearch 7 9 [4, 0, 6, 5, 2, 3, 1, 7] = out610) = true) ∧
    (decide (fastSearch 7 9 [0, 4, 6, 5, 2, 1, 7, 3] = out611) = true) ∧
    (decide (fastSearch 7 9 [4, 0, 5, 2, 6, 7, 3, 1] = out612) = true) ∧
    (decide (fastSearch 7 9 [4, 0, 2, 6, 5, 7, 3, 1] = out613) = true) ∧
    (decide (fastSearch 7 9 [0, 4, 6, 5, 2, 7, 3, 1] = out614) = true) := by decide +kernel

theorem checked610 : fastSearch 7 9 [4, 0, 6, 5, 2, 3, 1, 7] = out610 :=
  of_decide_eq_true checkedBatch610.1

theorem checked611 : fastSearch 7 9 [0, 4, 6, 5, 2, 1, 7, 3] = out611 :=
  of_decide_eq_true checkedBatch610.2.1

theorem checked612 : fastSearch 7 9 [4, 0, 5, 2, 6, 7, 3, 1] = out612 :=
  of_decide_eq_true checkedBatch610.2.2.1

theorem checked613 : fastSearch 7 9 [4, 0, 2, 6, 5, 7, 3, 1] = out613 :=
  of_decide_eq_true checkedBatch610.2.2.2.1

theorem checked614 : fastSearch 7 9 [0, 4, 6, 5, 2, 7, 3, 1] = out614 :=
  of_decide_eq_true checkedBatch610.2.2.2.2

def out615 : List Schedule := []

def out617 : List Schedule := []

def out618 : List Schedule := []

def out619 : List Schedule := []

private theorem checkedBatch615 :
    (decide (fastSearch 7 9 [4, 0, 6, 5, 2, 7, 3, 1] = out615) = true) ∧
    (decide (fastNext 7 [0, 4, 2, 5, 6, 1, 3, 7] = [[[0, 4], [2, 5], [6], [1], [3], [7]],
      [[0, 4], [2], [5, 6], [1], [3], [7]],
      [[0], [4], [2, 5, 6], [1], [3], [7]],
      [[0, 4], [2], [5], [6], [1, 3], [7]],
      [[0], [4], [2, 5], [6], [1, 3], [7]],
      [[0], [4], [2], [5, 6], [1, 3], [7]],
      [[0, 4], [2, 5, 6], [1, 3], [7]],
      [[0], [4], [2, 5, 6], [1], [3, 7]],
      [[0, 4], [2, 5], [6], [1, 3, 7]],
      [[0, 4], [2], [5, 6], [1, 3, 7]],
      [[0], [4], [2, 5, 6], [1, 3, 7]],
      [[0, 4], [2, 5, 6], [1, 3, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [0, 2, 5, 4, 6, 1, 3, 7] = out617) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 0, 5, 1, 6, 7, 3] = out618) = true) ∧
    (decide (fastSearch 7 10 [0, 5, 4, 2, 1, 6, 7, 3] = out619) = true) := by decide +kernel

theorem checked615 : fastSearch 7 9 [4, 0, 6, 5, 2, 7, 3, 1] = out615 :=
  of_decide_eq_true checkedBatch615.1

theorem next616 : fastNext 7 [0, 4, 2, 5, 6, 1, 3, 7] = [[[0, 4], [2, 5], [6], [1], [3], [7]], [[0, 4], [2], [5, 6], [1], [3], [7]], [[0], [4], [2, 5, 6], [1], [3], [7]], [[0, 4], [2], [5], [6], [1, 3], [7]], [[0], [4], [2, 5], [6], [1, 3], [7]], [[0], [4], [2], [5, 6], [1, 3], [7]], [[0, 4], [2, 5, 6], [1, 3], [7]], [[0], [4], [2, 5, 6], [1], [3, 7]], [[0, 4], [2, 5], [6], [1, 3, 7]], [[0, 4], [2], [5, 6], [1, 3, 7]], [[0], [4], [2, 5, 6], [1, 3, 7]], [[0, 4], [2, 5, 6], [1, 3, 7]]] :=
  of_decide_eq_true checkedBatch615.2.1

theorem checked617 : fastSearch 7 10 [0, 2, 5, 4, 6, 1, 3, 7] = out617 :=
  of_decide_eq_true checkedBatch615.2.2.1

theorem checked618 : fastSearch 7 10 [4, 2, 0, 5, 1, 6, 7, 3] = out618 :=
  of_decide_eq_true checkedBatch615.2.2.2.1

theorem checked619 : fastSearch 7 10 [0, 5, 4, 2, 1, 6, 7, 3] = out619 :=
  of_decide_eq_true checkedBatch615.2.2.2.2

end MarkedDeterminantCoverage7
