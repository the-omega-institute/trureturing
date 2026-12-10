/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction25
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction25.checked500
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out500 : List Schedule := [[[[2], [1, 6], [4], [3], [0, 7], [5]], [[2], [6], [1, 4], [3], [7], [0, 5]], [[2], [6], [4], [1, 3, 7], [5], [0]], [[2, 6], [4], [7], [3], [1, 5], [0]], [[6], [2, 4, 7], [3], [5], [1], [0]], [[6], [7], [4], [2, 3, 5], [1], [0]], [[6, 7], [4, 5], [3], [2], [1], [0]]]]

def out501 : List Schedule := []

def out502 : List Schedule := [[[[1], [2], [0, 3, 7], [6], [4], [5]], [[1], [2], [7], [3], [0, 6], [4, 5]], [[1, 2, 7], [3, 6], [0], [5], [4]], [[7], [2], [1, 6], [3], [0, 5], [4]], [[7], [2], [6], [1, 3, 5], [0], [4]], [[7], [2, 6], [5], [3], [1], [0, 4]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[1], [2], [0, 3, 7], [6], [4], [5]], [[1], [2], [7], [3], [0, 6], [4, 5]], [[1, 2, 7], [3, 6], [0], [5], [4]], [[7], [2], [1, 6], [3], [0, 5], [4]], [[7], [2, 6], [1], [3], [5], [0, 4]], [[7], [6], [2], [1, 3, 5], [4], [0]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[1], [2], [0, 3, 7], [6], [4], [5]], [[1], [2], [7], [3], [0, 6], [4, 5]], [[1, 2, 7], [3, 6], [0], [5], [4]], [[7], [2], [1, 6], [3], [0, 5], [4]], [[7], [2, 6], [1, 3, 5], [0, 4]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

def out503 : List Schedule := []

def out504 : List Schedule := []

private theorem checkedBatch500 :
    (decide (fastSearch 3 11 [2, 1, 6, 4, 3, 0, 7, 5] = out500) = true) ∧
    (decide (fastSearch 3 11 [2, 1, 0, 3, 4, 7, 6, 5] = out501) = true) ∧
    (decide (fastSearch 3 11 [1, 2, 0, 3, 7, 6, 4, 5] = out502) = true) ∧
    (decide (fastSearch 3 11 [1, 2, 3, 0, 7, 6, 4, 5] = out503) = true) ∧
    (decide (fastSearch 3 11 [2, 1, 0, 7, 6, 4, 3, 5] = out504) = true) := by decide +kernel

theorem checked500 : fastSearch 3 11 [2, 1, 6, 4, 3, 0, 7, 5] = out500 :=
  of_decide_eq_true checkedBatch500.1

theorem checked501 : fastSearch 3 11 [2, 1, 0, 3, 4, 7, 6, 5] = out501 :=
  of_decide_eq_true checkedBatch500.2.1

theorem checked502 : fastSearch 3 11 [1, 2, 0, 3, 7, 6, 4, 5] = out502 :=
  of_decide_eq_true checkedBatch500.2.2.1

theorem checked503 : fastSearch 3 11 [1, 2, 3, 0, 7, 6, 4, 5] = out503 :=
  of_decide_eq_true checkedBatch500.2.2.2.1

theorem checked504 : fastSearch 3 11 [2, 1, 0, 7, 6, 4, 3, 5] = out504 :=
  of_decide_eq_true checkedBatch500.2.2.2.2

def out505 : List Schedule := []

def out506 : List Schedule := []

def out508 : List Schedule := []

def out509 : List Schedule := []

private theorem checkedBatch505 :
    (decide (fastSearch 3 11 [1, 2, 7, 6, 4, 3, 0, 5] = out505) = true) ∧
    (decide (fastSearch 3 11 [2, 1, 7, 6, 4, 3, 0, 5] = out506) = true) ∧
    (decide (fastNext 3 [1, 2, 0, 3, 4, 6, 7, 5] = [[[1], [2], [0, 3, 4], [6], [7], [5]],
      [[1, 2], [0], [3], [4, 6], [7], [5]],
      [[1, 2], [0, 3, 4, 6], [7], [5]],
      [[1, 2], [0], [3], [4], [6, 7], [5]],
      [[1, 2], [0, 3, 4], [6, 7], [5]],
      [[1], [2], [0], [3], [4, 6, 7], [5]],
      [[1], [2], [0, 3], [4, 6, 7], [5]],
      [[1, 2], [0], [3, 4, 6, 7], [5]],
      [[1], [2], [0, 3, 4, 6, 7], [5]],
      [[1, 2], [0, 3, 4, 6, 7], [5]]]) = true) ∧
    (decide (fastSearch 3 12 [1, 4, 3, 2, 0, 6, 7, 5] = out508) = true) ∧
    (decide (fastSearch 3 10 [1, 6, 0, 3, 4, 2, 7, 5] = out509) = true) := by decide +kernel

theorem checked505 : fastSearch 3 11 [1, 2, 7, 6, 4, 3, 0, 5] = out505 :=
  of_decide_eq_true checkedBatch505.1

theorem checked506 : fastSearch 3 11 [2, 1, 7, 6, 4, 3, 0, 5] = out506 :=
  of_decide_eq_true checkedBatch505.2.1

theorem next507 : fastNext 3 [1, 2, 0, 3, 4, 6, 7, 5] = [[[1], [2], [0, 3, 4], [6], [7], [5]], [[1, 2], [0], [3], [4, 6], [7], [5]], [[1, 2], [0, 3, 4, 6], [7], [5]], [[1, 2], [0], [3], [4], [6, 7], [5]], [[1, 2], [0, 3, 4], [6, 7], [5]], [[1], [2], [0], [3], [4, 6, 7], [5]], [[1], [2], [0, 3], [4, 6, 7], [5]], [[1, 2], [0], [3, 4, 6, 7], [5]], [[1], [2], [0, 3, 4, 6, 7], [5]], [[1, 2], [0, 3, 4, 6, 7], [5]]] :=
  of_decide_eq_true checkedBatch505.2.2.1

theorem checked508 : fastSearch 3 12 [1, 4, 3, 2, 0, 6, 7, 5] = out508 :=
  of_decide_eq_true checkedBatch505.2.2.2.1

theorem checked509 : fastSearch 3 10 [1, 6, 0, 3, 4, 2, 7, 5] = out509 :=
  of_decide_eq_true checkedBatch505.2.2.2.2

def out510 : List Schedule := []

def out511 : List Schedule := []

def out512 : List Schedule := []

def out513 : List Schedule := []

private theorem checkedBatch510 :
    (decide (fastSearch 3 9 [6, 1, 0, 3, 7, 2, 4, 5] = out510) = true) ∧
    (decide (fastSearch 3 9 [6, 1, 0, 3, 2, 7, 5, 4] = out511) = true) ∧
    (decide (fastSearch 3 9 [1, 6, 0, 3, 7, 2, 5, 4] = out512) = true) ∧
    (decide (fastSearch 3 9 [6, 1, 3, 0, 7, 2, 5, 4] = out513) = true) ∧
    (decide (fastNext 3 [1, 6, 0, 3, 2, 7, 4, 5] = [[[1, 6], [0], [3], [2, 7], [4], [5]],
      [[1, 6], [0], [3], [2], [7], [4, 5]],
      [[1], [6], [0], [3], [2, 7], [4, 5]],
      [[1, 6], [0, 3], [2, 7], [4, 5]]]) = true) := by decide +kernel

theorem checked510 : fastSearch 3 9 [6, 1, 0, 3, 7, 2, 4, 5] = out510 :=
  of_decide_eq_true checkedBatch510.1

theorem checked511 : fastSearch 3 9 [6, 1, 0, 3, 2, 7, 5, 4] = out511 :=
  of_decide_eq_true checkedBatch510.2.1

theorem checked512 : fastSearch 3 9 [1, 6, 0, 3, 7, 2, 5, 4] = out512 :=
  of_decide_eq_true checkedBatch510.2.2.1

theorem checked513 : fastSearch 3 9 [6, 1, 3, 0, 7, 2, 5, 4] = out513 :=
  of_decide_eq_true checkedBatch510.2.2.2.1

theorem next514 : fastNext 3 [1, 6, 0, 3, 2, 7, 4, 5] = [[[1, 6], [0], [3], [2, 7], [4], [5]], [[1, 6], [0], [3], [2], [7], [4, 5]], [[1], [6], [0], [3], [2, 7], [4, 5]], [[1, 6], [0, 3], [2, 7], [4, 5]]] :=
  of_decide_eq_true checkedBatch510.2.2.2.2

def out515 : List Schedule := [[[[1], [0, 6], [3], [7], [4], [2, 5]], [[1], [6], [0, 3, 7], [4], [5], [2]], [[1, 6], [7], [3], [0, 4], [5], [2]], [[6], [1, 7], [3], [4], [0, 5], [2]], [[6], [7], [1, 3, 4, 5], [0, 2]], [[6, 7], [5], [4], [3], [1, 2], [0]]]]

def out517 : List Schedule := []

def out518 : List Schedule := []

def out519 : List Schedule := []

private theorem checkedBatch515 :
    (decide (fastSearch 3 10 [1, 0, 6, 3, 7, 4, 2, 5] = out515) = true) ∧
    (decide (fastNext 3 [1, 0, 6, 3, 2, 4, 7, 5] = [[[1], [0, 6], [3], [2, 4], [7], [5]],
      [[1], [0, 6], [3], [2], [4, 7], [5]],
      [[1], [0], [6], [3], [2, 4, 7], [5]]]) = true) ∧
    (decide (fastSearch 3 9 [6, 2, 1, 3, 0, 7, 4, 5] = out517) = true) ∧
    (decide (fastSearch 3 9 [2, 1, 6, 3, 7, 0, 4, 5] = out518) = true) ∧
    (decide (fastSearch 3 9 [1, 6, 2, 3, 7, 0, 4, 5] = out519) = true) := by decide +kernel

theorem checked515 : fastSearch 3 10 [1, 0, 6, 3, 7, 4, 2, 5] = out515 :=
  of_decide_eq_true checkedBatch515.1

theorem next516 : fastNext 3 [1, 0, 6, 3, 2, 4, 7, 5] = [[[1], [0, 6], [3], [2, 4], [7], [5]], [[1], [0, 6], [3], [2], [4, 7], [5]], [[1], [0], [6], [3], [2, 4, 7], [5]]] :=
  of_decide_eq_true checkedBatch515.2.1

theorem checked517 : fastSearch 3 9 [6, 2, 1, 3, 0, 7, 4, 5] = out517 :=
  of_decide_eq_true checkedBatch515.2.2.1

theorem checked518 : fastSearch 3 9 [2, 1, 6, 3, 7, 0, 4, 5] = out518 :=
  of_decide_eq_true checkedBatch515.2.2.2.1

theorem checked519 : fastSearch 3 9 [1, 6, 2, 3, 7, 0, 4, 5] = out519 :=
  of_decide_eq_true checkedBatch515.2.2.2.2

end MarkedDeterminantCoverage3
