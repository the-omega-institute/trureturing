/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction25
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction25.next500
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out502 : List Schedule := []

def out503 : List Schedule := []

def out504 : List Schedule := []

private theorem checkedBatch500 :
    (decide (fastNext 2 [2, 1, 4, 0, 3, 7, 5, 6] = [[[2], [1, 4], [0, 3], [7], [5], [6]],
      [[2], [1, 4], [0], [3, 7], [5], [6]],
      [[2], [1], [4], [0, 3, 7], [5], [6]],
      [[2], [1, 4], [0], [3], [7], [5, 6]],
      [[2], [1], [4], [0, 3], [7], [5, 6]],
      [[2], [1], [4], [0], [3, 7], [5, 6]],
      [[2], [1, 4], [0, 3, 7], [5, 6]]]) = true) ∧
    (decide (fastNext 2 [2, 1, 0, 4, 3, 5, 7, 6] = [[[2], [1], [0, 4], [3, 5], [7], [6]],
      [[2], [1], [0, 4], [3], [5, 7], [6]],
      [[2], [1], [0], [4], [3, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 2 13 [1, 0, 4, 3, 2, 5, 7, 6] = out502) = true) ∧
    (decide (fastSearch 2 13 [0, 4, 3, 2, 1, 5, 7, 6] = out503) = true) ∧
    (decide (fastSearch 2 13 [4, 3, 2, 1, 0, 5, 7, 6] = out504) = true) := by decide +kernel

theorem next500 : fastNext 2 [2, 1, 4, 0, 3, 7, 5, 6] = [[[2], [1, 4], [0, 3], [7], [5], [6]], [[2], [1, 4], [0], [3, 7], [5], [6]], [[2], [1], [4], [0, 3, 7], [5], [6]], [[2], [1, 4], [0], [3], [7], [5, 6]], [[2], [1], [4], [0, 3], [7], [5, 6]], [[2], [1], [4], [0], [3, 7], [5, 6]], [[2], [1, 4], [0, 3, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch500.1

theorem next501 : fastNext 2 [2, 1, 0, 4, 3, 5, 7, 6] = [[[2], [1], [0, 4], [3, 5], [7], [6]], [[2], [1], [0, 4], [3], [5, 7], [6]], [[2], [1], [0], [4], [3, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch500.2.1

theorem checked502 : fastSearch 2 13 [1, 0, 4, 3, 2, 5, 7, 6] = out502 :=
  of_decide_eq_true checkedBatch500.2.2.1

theorem checked503 : fastSearch 2 13 [0, 4, 3, 2, 1, 5, 7, 6] = out503 :=
  of_decide_eq_true checkedBatch500.2.2.2.1

theorem checked504 : fastSearch 2 13 [4, 3, 2, 1, 0, 5, 7, 6] = out504 :=
  of_decide_eq_true checkedBatch500.2.2.2.2

def out505 : List Schedule := []

def out506 : List Schedule := []

def out507 : List Schedule := []

def out508 : List Schedule := []

def out509 : List Schedule := []

private theorem checkedBatch505 :
    (decide (fastSearch 2 12 [5, 3, 2, 1, 0, 4, 7, 6] = out505) = true) ∧
    (decide (fastSearch 2 11 [1, 3, 2, 0, 5, 7, 4, 6] = out506) = true) ∧
    (decide (fastSearch 2 11 [1, 0, 2, 7, 5, 3, 4, 6] = out507) = true) ∧
    (decide (fastSearch 2 11 [1, 2, 0, 7, 5, 3, 4, 6] = out508) = true) ∧
    (decide (fastSearch 2 11 [1, 7, 5, 3, 2, 0, 4, 6] = out509) = true) := by decide +kernel

theorem checked505 : fastSearch 2 12 [5, 3, 2, 1, 0, 4, 7, 6] = out505 :=
  of_decide_eq_true checkedBatch505.1

theorem checked506 : fastSearch 2 11 [1, 3, 2, 0, 5, 7, 4, 6] = out506 :=
  of_decide_eq_true checkedBatch505.2.1

theorem checked507 : fastSearch 2 11 [1, 0, 2, 7, 5, 3, 4, 6] = out507 :=
  of_decide_eq_true checkedBatch505.2.2.1

theorem checked508 : fastSearch 2 11 [1, 2, 0, 7, 5, 3, 4, 6] = out508 :=
  of_decide_eq_true checkedBatch505.2.2.2.1

theorem checked509 : fastSearch 2 11 [1, 7, 5, 3, 2, 0, 4, 6] = out509 :=
  of_decide_eq_true checkedBatch505.2.2.2.2

def out510 : List Schedule := []

def out511 : List Schedule := []

def out512 : List Schedule := []

def out513 : List Schedule := []

def out514 : List Schedule := []

private theorem checkedBatch510 :
    (decide (fastSearch 2 11 [1, 0, 2, 5, 3, 7, 6, 4] = out510) = true) ∧
    (decide (fastSearch 2 11 [1, 5, 3, 2, 0, 7, 6, 4] = out511) = true) ∧
    (decide (fastSearch 2 11 [1, 0, 2, 3, 7, 5, 6, 4] = out512) = true) ∧
    (decide (fastSearch 2 11 [1, 3, 2, 0, 7, 5, 6, 4] = out513) = true) ∧
    (decide (fastSearch 2 11 [1, 0, 7, 5, 3, 2, 6, 4] = out514) = true) := by decide +kernel

theorem checked510 : fastSearch 2 11 [1, 0, 2, 5, 3, 7, 6, 4] = out510 :=
  of_decide_eq_true checkedBatch510.1

theorem checked511 : fastSearch 2 11 [1, 5, 3, 2, 0, 7, 6, 4] = out511 :=
  of_decide_eq_true checkedBatch510.2.1

theorem checked512 : fastSearch 2 11 [1, 0, 2, 3, 7, 5, 6, 4] = out512 :=
  of_decide_eq_true checkedBatch510.2.2.1

theorem checked513 : fastSearch 2 11 [1, 3, 2, 0, 7, 5, 6, 4] = out513 :=
  of_decide_eq_true checkedBatch510.2.2.2.1

theorem checked514 : fastSearch 2 11 [1, 0, 7, 5, 3, 2, 6, 4] = out514 :=
  of_decide_eq_true checkedBatch510.2.2.2.2

def out515 : List Schedule := []

def out517 : List Schedule := []

def out518 : List Schedule := []

def out519 : List Schedule := []

private theorem checkedBatch515 :
    (decide (fastSearch 2 11 [1, 7, 5, 3, 2, 0, 6, 4] = out515) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 3, 5, 7, 4, 6] = [[[1], [0, 2, 3], [5], [7], [4], [6]],
      [[1], [0], [2], [3, 5, 7], [4], [6]],
      [[1], [0, 2], [3, 5, 7], [4], [6]],
      [[1], [0, 2, 3, 5, 7], [4], [6]],
      [[1], [0], [2], [3, 5], [7], [4, 6]],
      [[1], [0, 2, 3, 5], [7], [4, 6]],
      [[1], [0], [2], [3], [5, 7], [4, 6]],
      [[1], [0, 2, 3], [5, 7], [4, 6]],
      [[1], [0], [2, 3, 5, 7], [4, 6]],
      [[1], [0, 2, 3, 5, 7], [4, 6]]]) = true) ∧
    (decide (fastSearch 2 12 [3, 2, 1, 0, 5, 7, 4, 6] = out517) = true) ∧
    (decide (fastSearch 2 10 [5, 0, 2, 3, 1, 7, 4, 6] = out518) = true) ∧
    (decide (fastSearch 2 10 [5, 0, 2, 1, 7, 3, 4, 6] = out519) = true) := by decide +kernel

theorem checked515 : fastSearch 2 11 [1, 7, 5, 3, 2, 0, 6, 4] = out515 :=
  of_decide_eq_true checkedBatch515.1

theorem next516 : fastNext 2 [1, 0, 2, 3, 5, 7, 4, 6] = [[[1], [0, 2, 3], [5], [7], [4], [6]], [[1], [0], [2], [3, 5, 7], [4], [6]], [[1], [0, 2], [3, 5, 7], [4], [6]], [[1], [0, 2, 3, 5, 7], [4], [6]], [[1], [0], [2], [3, 5], [7], [4, 6]], [[1], [0, 2, 3, 5], [7], [4, 6]], [[1], [0], [2], [3], [5, 7], [4, 6]], [[1], [0, 2, 3], [5, 7], [4, 6]], [[1], [0], [2, 3, 5, 7], [4, 6]], [[1], [0, 2, 3, 5, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch515.2.1

theorem checked517 : fastSearch 2 12 [3, 2, 1, 0, 5, 7, 4, 6] = out517 :=
  of_decide_eq_true checkedBatch515.2.2.1

theorem checked518 : fastSearch 2 10 [5, 0, 2, 3, 1, 7, 4, 6] = out518 :=
  of_decide_eq_true checkedBatch515.2.2.2.1

theorem checked519 : fastSearch 2 10 [5, 0, 2, 1, 7, 3, 4, 6] = out519 :=
  of_decide_eq_true checkedBatch515.2.2.2.2

end MarkedDeterminantCoverage2
