/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction30
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction30.next600
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out601 : List Schedule := []

def out602 : List Schedule := []

private theorem checkedBatch600 :
    (decide (fastNext 5 [1, 4, 0, 7, 2, 3, 6, 5] = [[[1, 4], [0, 7], [2], [3], [6], [5]],
      [[1, 4], [0], [7], [2, 3], [6], [5]],
      [[1], [4], [0, 7], [2, 3], [6], [5]],
      [[1, 4], [0], [7], [2], [3, 6], [5]],
      [[1], [4], [0, 7], [2], [3, 6], [5]],
      [[1], [4], [0], [7], [2, 3, 6], [5]],
      [[1, 4], [0, 7], [2, 3, 6], [5]]]) = true) ∧
    (decide (fastSearch 5 11 [1, 4, 0, 2, 7, 6, 3, 5] = out601) = true) ∧
    (decide (fastSearch 5 11 [1, 0, 4, 7, 2, 6, 3, 5] = out602) = true) ∧
    (decide (fastNext 5 [1, 0, 4, 2, 7, 3, 6, 5] = [[[1], [0, 4], [2, 7], [3], [6], [5]],
      [[1], [0, 4], [2], [7], [3, 6], [5]],
      [[1], [0], [4], [2, 7], [3, 6], [5]]]) = true) ∧
    (decide (fastNext 5 [1, 0, 2, 4, 3, 7, 6, 5] = [[[1], [0, 2, 4], [3], [7], [6], [5]],
      [[1], [0, 2], [4], [3, 7], [6], [5]],
      [[1], [0], [2, 4], [3, 7], [6], [5]]]) = true) := by decide +kernel

theorem next600 : fastNext 5 [1, 4, 0, 7, 2, 3, 6, 5] = [[[1, 4], [0, 7], [2], [3], [6], [5]], [[1, 4], [0], [7], [2, 3], [6], [5]], [[1], [4], [0, 7], [2, 3], [6], [5]], [[1, 4], [0], [7], [2], [3, 6], [5]], [[1], [4], [0, 7], [2], [3, 6], [5]], [[1], [4], [0], [7], [2, 3, 6], [5]], [[1, 4], [0, 7], [2, 3, 6], [5]]] :=
  of_decide_eq_true checkedBatch600.1

theorem checked601 : fastSearch 5 11 [1, 4, 0, 2, 7, 6, 3, 5] = out601 :=
  of_decide_eq_true checkedBatch600.2.1

theorem checked602 : fastSearch 5 11 [1, 0, 4, 7, 2, 6, 3, 5] = out602 :=
  of_decide_eq_true checkedBatch600.2.2.1

theorem next603 : fastNext 5 [1, 0, 4, 2, 7, 3, 6, 5] = [[[1], [0, 4], [2, 7], [3], [6], [5]], [[1], [0, 4], [2], [7], [3, 6], [5]], [[1], [0], [4], [2, 7], [3, 6], [5]]] :=
  of_decide_eq_true checkedBatch600.2.2.2.1

theorem next604 : fastNext 5 [1, 0, 2, 4, 3, 7, 6, 5] = [[[1], [0, 2, 4], [3], [7], [6], [5]], [[1], [0, 2], [4], [3, 7], [6], [5]], [[1], [0], [2, 4], [3, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch600.2.2.2.2

def out605 : List Schedule := []

def out606 : List Schedule := []

def out607 : List Schedule := []

def out608 : List Schedule := []

private theorem checkedBatch605 :
    (decide (fastSearch 5 11 [2, 4, 1, 0, 7, 3, 6, 5] = out605) = true) ∧
    (decide (fastSearch 5 11 [2, 0, 7, 4, 1, 3, 6, 5] = out606) = true) ∧
    (decide (fastSearch 5 11 [2, 0, 4, 1, 7, 6, 3, 5] = out607) = true) ∧
    (decide (fastSearch 5 11 [2, 0, 1, 7, 4, 6, 3, 5] = out608) = true) ∧
    (decide (fastNext 5 [2, 0, 1, 4, 7, 3, 6, 5] = [[[2], [0, 1, 4], [7], [3], [6], [5]],
      [[2], [0, 1], [4, 7], [3], [6], [5]],
      [[2], [0], [1, 4, 7], [3], [6], [5]],
      [[2], [0, 1], [4], [7], [3, 6], [5]],
      [[2], [0], [1, 4], [7], [3, 6], [5]],
      [[2], [0], [1], [4, 7], [3, 6], [5]]]) = true) := by decide +kernel

theorem checked605 : fastSearch 5 11 [2, 4, 1, 0, 7, 3, 6, 5] = out605 :=
  of_decide_eq_true checkedBatch605.1

theorem checked606 : fastSearch 5 11 [2, 0, 7, 4, 1, 3, 6, 5] = out606 :=
  of_decide_eq_true checkedBatch605.2.1

theorem checked607 : fastSearch 5 11 [2, 0, 4, 1, 7, 6, 3, 5] = out607 :=
  of_decide_eq_true checkedBatch605.2.2.1

theorem checked608 : fastSearch 5 11 [2, 0, 1, 7, 4, 6, 3, 5] = out608 :=
  of_decide_eq_true checkedBatch605.2.2.2.1

theorem next609 : fastNext 5 [2, 0, 1, 4, 7, 3, 6, 5] = [[[2], [0, 1, 4], [7], [3], [6], [5]], [[2], [0, 1], [4, 7], [3], [6], [5]], [[2], [0], [1, 4, 7], [3], [6], [5]], [[2], [0, 1], [4], [7], [3, 6], [5]], [[2], [0], [1, 4], [7], [3, 6], [5]], [[2], [0], [1], [4, 7], [3, 6], [5]]] :=
  of_decide_eq_true checkedBatch605.2.2.2.2

def out610 : List Schedule := []

def out611 : List Schedule := []

def out612 : List Schedule := []

def out613 : List Schedule := []

def out614 : List Schedule := []

private theorem checkedBatch610 :
    (decide (fastSearch 5 11 [4, 2, 0, 1, 7, 3, 6, 5] = out610) = true) ∧
    (decide (fastSearch 5 10 [2, 7, 4, 0, 1, 3, 6, 5] = out611) = true) ∧
    (decide (fastSearch 5 10 [2, 4, 0, 7, 3, 1, 6, 5] = out612) = true) ∧
    (decide (fastSearch 5 10 [2, 0, 7, 4, 3, 1, 6, 5] = out613) = true) ∧
    (decide (fastSearch 5 10 [2, 0, 7, 4, 1, 6, 3, 5] = out614) = true) := by decide +kernel

theorem checked610 : fastSearch 5 11 [4, 2, 0, 1, 7, 3, 6, 5] = out610 :=
  of_decide_eq_true checkedBatch610.1

theorem checked611 : fastSearch 5 10 [2, 7, 4, 0, 1, 3, 6, 5] = out611 :=
  of_decide_eq_true checkedBatch610.2.1

theorem checked612 : fastSearch 5 10 [2, 4, 0, 7, 3, 1, 6, 5] = out612 :=
  of_decide_eq_true checkedBatch610.2.2.1

theorem checked613 : fastSearch 5 10 [2, 0, 7, 4, 3, 1, 6, 5] = out613 :=
  of_decide_eq_true checkedBatch610.2.2.2.1

theorem checked614 : fastSearch 5 10 [2, 0, 7, 4, 1, 6, 3, 5] = out614 :=
  of_decide_eq_true checkedBatch610.2.2.2.2

def out615 : List Schedule := []

def out616 : List Schedule := []

def out618 : List Schedule := []

def out619 : List Schedule := []

private theorem checkedBatch615 :
    (decide (fastSearch 5 10 [2, 0, 4, 7, 6, 3, 1, 5] = out615) = true) ∧
    (decide (fastSearch 5 10 [2, 7, 4, 0, 6, 3, 1, 5] = out616) = true) ∧
    (decide (fastNext 5 [2, 0, 4, 7, 1, 3, 6, 5] = [[[2], [0, 4, 7], [1], [3], [6], [5]],
      [[2], [0, 4], [7], [1, 3], [6], [5]],
      [[2], [0], [4, 7], [1, 3], [6], [5]],
      [[2], [0, 4], [7], [1], [3, 6], [5]],
      [[2], [0], [4, 7], [1], [3, 6], [5]],
      [[2], [0], [4], [7], [1, 3, 6], [5]],
      [[2], [0, 4, 7], [1, 3, 6], [5]]]) = true) ∧
    (decide (fastSearch 5 10 [4, 0, 7, 2, 1, 3, 6, 5] = out618) = true) ∧
    (decide (fastSearch 5 10 [4, 0, 2, 7, 3, 1, 6, 5] = out619) = true) := by decide +kernel

theorem checked615 : fastSearch 5 10 [2, 0, 4, 7, 6, 3, 1, 5] = out615 :=
  of_decide_eq_true checkedBatch615.1

theorem checked616 : fastSearch 5 10 [2, 7, 4, 0, 6, 3, 1, 5] = out616 :=
  of_decide_eq_true checkedBatch615.2.1

theorem next617 : fastNext 5 [2, 0, 4, 7, 1, 3, 6, 5] = [[[2], [0, 4, 7], [1], [3], [6], [5]], [[2], [0, 4], [7], [1, 3], [6], [5]], [[2], [0], [4, 7], [1, 3], [6], [5]], [[2], [0, 4], [7], [1], [3, 6], [5]], [[2], [0], [4, 7], [1], [3, 6], [5]], [[2], [0], [4], [7], [1, 3, 6], [5]], [[2], [0, 4, 7], [1, 3, 6], [5]]] :=
  of_decide_eq_true checkedBatch615.2.2.1

theorem checked618 : fastSearch 5 10 [4, 0, 7, 2, 1, 3, 6, 5] = out618 :=
  of_decide_eq_true checkedBatch615.2.2.2.1

theorem checked619 : fastSearch 5 10 [4, 0, 2, 7, 3, 1, 6, 5] = out619 :=
  of_decide_eq_true checkedBatch615.2.2.2.2

end MarkedDeterminantCoverage5
