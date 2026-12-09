/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction25
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction25.checked500
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out500 : List Schedule := []

def out501 : List Schedule := []

def out502 : List Schedule := []

def out503 : List Schedule := []

def out504 : List Schedule := []

private theorem checkedBatch500 :
    (decide (fastSearch 4 11 [2, 1, 0, 3, 4, 7, 6, 5] = out500) = true) ∧
    (decide (fastSearch 4 10 [3, 2, 1, 0, 4, 7, 6, 5] = out501) = true) ∧
    (decide (fastSearch 4 10 [3, 2, 1, 4, 0, 7, 6, 5] = out502) = true) ∧
    (decide (fastSearch 4 10 [3, 2, 1, 0, 7, 4, 6, 5] = out503) = true) ∧
    (decide (fastSearch 4 9 [3, 2, 1, 7, 4, 0, 6, 5] = out504) = true) := by decide +kernel

theorem checked500 : fastSearch 4 11 [2, 1, 0, 3, 4, 7, 6, 5] = out500 :=
  of_decide_eq_true checkedBatch500.1

theorem checked501 : fastSearch 4 10 [3, 2, 1, 0, 4, 7, 6, 5] = out501 :=
  of_decide_eq_true checkedBatch500.2.1

theorem checked502 : fastSearch 4 10 [3, 2, 1, 4, 0, 7, 6, 5] = out502 :=
  of_decide_eq_true checkedBatch500.2.2.1

theorem checked503 : fastSearch 4 10 [3, 2, 1, 0, 7, 4, 6, 5] = out503 :=
  of_decide_eq_true checkedBatch500.2.2.2.1

theorem checked504 : fastSearch 4 9 [3, 2, 1, 7, 4, 0, 6, 5] = out504 :=
  of_decide_eq_true checkedBatch500.2.2.2.2

def out505 : List Schedule := []

def out506 : List Schedule := []

def out507 : List Schedule := []

def out508 : List Schedule := []

def out509 : List Schedule := []

private theorem checkedBatch505 :
    (decide (fastSearch 4 9 [2, 1, 7, 3, 4, 0, 6, 5] = out505) = true) ∧
    (decide (fastSearch 4 9 [1, 7, 3, 2, 4, 0, 6, 5] = out506) = true) ∧
    (decide (fastSearch 4 9 [2, 1, 3, 7, 4, 6, 0, 5] = out507) = true) ∧
    (decide (fastSearch 4 9 [1, 3, 2, 7, 4, 6, 0, 5] = out508) = true) ∧
    (decide (fastSearch 4 9 [1, 2, 7, 3, 4, 6, 0, 5] = out509) = true) := by decide +kernel

theorem checked505 : fastSearch 4 9 [2, 1, 7, 3, 4, 0, 6, 5] = out505 :=
  of_decide_eq_true checkedBatch505.1

theorem checked506 : fastSearch 4 9 [1, 7, 3, 2, 4, 0, 6, 5] = out506 :=
  of_decide_eq_true checkedBatch505.2.1

theorem checked507 : fastSearch 4 9 [2, 1, 3, 7, 4, 6, 0, 5] = out507 :=
  of_decide_eq_true checkedBatch505.2.2.1

theorem checked508 : fastSearch 4 9 [1, 3, 2, 7, 4, 6, 0, 5] = out508 :=
  of_decide_eq_true checkedBatch505.2.2.2.1

theorem checked509 : fastSearch 4 9 [1, 2, 7, 3, 4, 6, 0, 5] = out509 :=
  of_decide_eq_true checkedBatch505.2.2.2.2

def out511 : List Schedule := []

def out513 : List Schedule := []

def out514 : List Schedule := []

private theorem checkedBatch510 :
    (decide (fastNext 4 [1, 2, 3, 7, 4, 0, 6, 5] = [[[1, 2, 3], [7], [4], [0], [6], [5]],
      [[1, 2], [3, 7], [4], [0], [6], [5]],
      [[1], [2, 3, 7], [4], [0], [6], [5]],
      [[1, 2], [3], [7], [4], [0, 6], [5]],
      [[1], [2, 3], [7], [4], [0, 6], [5]],
      [[1], [2], [3, 7], [4], [0, 6], [5]]]) = true) ∧
    (decide (fastSearch 4 10 [3, 2, 1, 7, 4, 0, 6, 5] = out511) = true) ∧
    (decide (fastNext 4 [1, 2, 3, 0, 4, 7, 6, 5] = [[[1, 2, 3], [0], [4], [7], [6], [5]],
      [[1, 2, 3], [0, 4], [7], [6], [5]],
      [[1, 2, 3], [0], [4, 7], [6], [5]],
      [[1], [2], [3], [0, 4, 7], [6], [5]],
      [[1, 2, 3], [0, 4, 7], [6], [5]]]) = true) ∧
    (decide (fastSearch 4 11 [2, 1, 4, 3, 0, 7, 6, 5] = out513) = true) ∧
    (decide (fastSearch 4 11 [2, 1, 3, 0, 7, 6, 4, 5] = out514) = true) := by decide +kernel

theorem next510 : fastNext 4 [1, 2, 3, 7, 4, 0, 6, 5] = [[[1, 2, 3], [7], [4], [0], [6], [5]], [[1, 2], [3, 7], [4], [0], [6], [5]], [[1], [2, 3, 7], [4], [0], [6], [5]], [[1, 2], [3], [7], [4], [0, 6], [5]], [[1], [2, 3], [7], [4], [0, 6], [5]], [[1], [2], [3, 7], [4], [0, 6], [5]]] :=
  of_decide_eq_true checkedBatch510.1

theorem checked511 : fastSearch 4 10 [3, 2, 1, 7, 4, 0, 6, 5] = out511 :=
  of_decide_eq_true checkedBatch510.2.1

theorem next512 : fastNext 4 [1, 2, 3, 0, 4, 7, 6, 5] = [[[1, 2, 3], [0], [4], [7], [6], [5]], [[1, 2, 3], [0, 4], [7], [6], [5]], [[1, 2, 3], [0], [4, 7], [6], [5]], [[1], [2], [3], [0, 4, 7], [6], [5]], [[1, 2, 3], [0, 4, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch510.2.2.1

theorem checked513 : fastSearch 4 11 [2, 1, 4, 3, 0, 7, 6, 5] = out513 :=
  of_decide_eq_true checkedBatch510.2.2.2.1

theorem checked514 : fastSearch 4 11 [2, 1, 3, 0, 7, 6, 4, 5] = out514 :=
  of_decide_eq_true checkedBatch510.2.2.2.2

def out515 : List Schedule := []

def out516 : List Schedule := []

def out517 : List Schedule := []

def out519 : List Schedule := [[[[1, 6], [3], [0], [4], [2, 7], [5]], [[6], [1], [3], [0, 4, 7], [2], [5]], [[6], [1], [3, 7], [4], [0], [2, 5]], [[6], [1, 7], [3], [4], [0, 5], [2]], [[6], [7], [1, 3, 4, 5], [0, 2]], [[6, 7], [5], [4], [3], [1, 2], [0]]]]

private theorem checkedBatch515 :
    (decide (fastSearch 4 11 [2, 1, 0, 7, 6, 4, 3, 5] = out515) = true) ∧
    (decide (fastSearch 4 11 [1, 2, 7, 6, 4, 3, 0, 5] = out516) = true) ∧
    (decide (fastSearch 4 11 [2, 1, 7, 6, 4, 3, 0, 5] = out517) = true) ∧
    (decide (fastNext 4 [1, 2, 0, 3, 4, 6, 7, 5] = [[[1, 2], [0, 3], [4], [6], [7], [5]],
      [[1], [2], [0], [3, 4, 6], [7], [5]],
      [[1, 2], [0, 3, 4, 6], [7], [5]],
      [[1, 2], [0], [3], [4], [6, 7], [5]],
      [[1], [2], [0, 3], [4], [6, 7], [5]],
      [[1, 2], [0, 3, 4], [6, 7], [5]],
      [[1, 2], [0, 3], [4, 6, 7], [5]],
      [[1, 2], [0], [3, 4, 6, 7], [5]],
      [[1], [2], [0, 3, 4, 6, 7], [5]],
      [[1, 2], [0, 3, 4, 6, 7], [5]]]) = true) ∧
    (decide (fastSearch 4 10 [1, 6, 3, 0, 4, 2, 7, 5] = out519) = true) := by decide +kernel

theorem checked515 : fastSearch 4 11 [2, 1, 0, 7, 6, 4, 3, 5] = out515 :=
  of_decide_eq_true checkedBatch515.1

theorem checked516 : fastSearch 4 11 [1, 2, 7, 6, 4, 3, 0, 5] = out516 :=
  of_decide_eq_true checkedBatch515.2.1

theorem checked517 : fastSearch 4 11 [2, 1, 7, 6, 4, 3, 0, 5] = out517 :=
  of_decide_eq_true checkedBatch515.2.2.1

theorem next518 : fastNext 4 [1, 2, 0, 3, 4, 6, 7, 5] = [[[1, 2], [0, 3], [4], [6], [7], [5]], [[1], [2], [0], [3, 4, 6], [7], [5]], [[1, 2], [0, 3, 4, 6], [7], [5]], [[1, 2], [0], [3], [4], [6, 7], [5]], [[1], [2], [0, 3], [4], [6, 7], [5]], [[1, 2], [0, 3, 4], [6, 7], [5]], [[1, 2], [0, 3], [4, 6, 7], [5]], [[1, 2], [0], [3, 4, 6, 7], [5]], [[1], [2], [0, 3, 4, 6, 7], [5]], [[1, 2], [0, 3, 4, 6, 7], [5]]] :=
  of_decide_eq_true checkedBatch515.2.2.2.1

theorem checked519 : fastSearch 4 10 [1, 6, 3, 0, 4, 2, 7, 5] = out519 :=
  of_decide_eq_true checkedBatch515.2.2.2.2

end MarkedDeterminantCoverage4
