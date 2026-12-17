/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction25
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction25.next500
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out501 : List Schedule := []

def out502 : List Schedule := []

def out503 : List Schedule := []

def out504 : List Schedule := []

private theorem checkedBatch500 :
    (decide (fastNext 0 [0, 3, 5, 1, 2, 4, 7, 6] = [[[0], [3, 5], [1, 2], [4], [7], [6]],
      [[0], [3, 5], [1], [2, 4], [7], [6]],
      [[0], [3], [5], [1, 2, 4], [7], [6]],
      [[0, 3], [5], [1, 2, 4], [7], [6]],
      [[0, 3, 5], [1, 2, 4], [7], [6]],
      [[0], [3, 5], [1], [2], [4, 7], [6]],
      [[0], [3], [5], [1, 2], [4, 7], [6]],
      [[0, 3, 5], [1, 2], [4, 7], [6]],
      [[0], [3], [5], [1], [2, 4, 7], [6]],
      [[0, 3], [5], [1], [2, 4, 7], [6]],
      [[0, 3, 5], [1], [2, 4, 7], [6]],
      [[0, 3], [5], [1, 2, 4, 7], [6]],
      [[0, 3, 5], [1, 2, 4, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 3, 4, 1, 7, 2, 6] = out501) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 3, 1, 7, 4, 2, 6] = out502) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 5, 7, 4, 1, 2, 6] = out503) = true) ∧
    (decide (fastSearch 0 9 [3, 0, 5, 7, 4, 1, 2, 6] = out504) = true) := by decide +kernel

theorem next500 : fastNext 0 [0, 3, 5, 1, 2, 4, 7, 6] = [[[0], [3, 5], [1, 2], [4], [7], [6]], [[0], [3, 5], [1], [2, 4], [7], [6]], [[0], [3], [5], [1, 2, 4], [7], [6]], [[0, 3], [5], [1, 2, 4], [7], [6]], [[0, 3, 5], [1, 2, 4], [7], [6]], [[0], [3, 5], [1], [2], [4, 7], [6]], [[0], [3], [5], [1, 2], [4, 7], [6]], [[0, 3, 5], [1, 2], [4, 7], [6]], [[0], [3], [5], [1], [2, 4, 7], [6]], [[0, 3], [5], [1], [2, 4, 7], [6]], [[0, 3, 5], [1], [2, 4, 7], [6]], [[0, 3], [5], [1, 2, 4, 7], [6]], [[0, 3, 5], [1, 2, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch500.1

theorem checked501 : fastSearch 0 9 [0, 5, 3, 4, 1, 7, 2, 6] = out501 :=
  of_decide_eq_true checkedBatch500.2.1

theorem checked502 : fastSearch 0 9 [0, 5, 3, 1, 7, 4, 2, 6] = out502 :=
  of_decide_eq_true checkedBatch500.2.2.1

theorem checked503 : fastSearch 0 9 [0, 3, 5, 7, 4, 1, 2, 6] = out503 :=
  of_decide_eq_true checkedBatch500.2.2.2.1

theorem checked504 : fastSearch 0 9 [3, 0, 5, 7, 4, 1, 2, 6] = out504 :=
  of_decide_eq_true checkedBatch500.2.2.2.2

def out505 : List Schedule := []

def out506 : List Schedule := []

def out507 : List Schedule := []

def out508 : List Schedule := []

def out509 : List Schedule := []

private theorem checkedBatch505 :
    (decide (fastSearch 0 9 [5, 3, 0, 7, 4, 1, 2, 6] = out505) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 3, 1, 4, 7, 6, 2] = out506) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 5, 4, 1, 7, 6, 2] = out507) = true) ∧
    (decide (fastSearch 0 9 [5, 3, 0, 4, 1, 7, 6, 2] = out508) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 5, 1, 7, 4, 6, 2] = out509) = true) := by decide +kernel

theorem checked505 : fastSearch 0 9 [5, 3, 0, 7, 4, 1, 2, 6] = out505 :=
  of_decide_eq_true checkedBatch505.1

theorem checked506 : fastSearch 0 9 [0, 5, 3, 1, 4, 7, 6, 2] = out506 :=
  of_decide_eq_true checkedBatch505.2.1

theorem checked507 : fastSearch 0 9 [0, 3, 5, 4, 1, 7, 6, 2] = out507 :=
  of_decide_eq_true checkedBatch505.2.2.1

theorem checked508 : fastSearch 0 9 [5, 3, 0, 4, 1, 7, 6, 2] = out508 :=
  of_decide_eq_true checkedBatch505.2.2.2.1

theorem checked509 : fastSearch 0 9 [0, 3, 5, 1, 7, 4, 6, 2] = out509 :=
  of_decide_eq_true checkedBatch505.2.2.2.2

def out510 : List Schedule := []

def out511 : List Schedule := []

def out512 : List Schedule := []

private theorem checkedBatch510 :
    (decide (fastSearch 0 9 [5, 3, 0, 1, 7, 4, 6, 2] = out510) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 3, 7, 4, 1, 6, 2] = out511) = true) ∧
    (decide (fastSearch 0 9 [5, 3, 0, 7, 4, 1, 6, 2] = out512) = true) ∧
    (decide (fastNext 0 [0, 3, 5, 1, 4, 7, 2, 6] = [[[0], [3, 5], [1, 4], [7], [2], [6]],
      [[0], [3, 5], [1], [4, 7], [2], [6]],
      [[0], [3], [5], [1, 4, 7], [2], [6]],
      [[0, 3], [5], [1, 4, 7], [2], [6]],
      [[0, 3, 5], [1, 4, 7], [2], [6]],
      [[0], [3, 5], [1], [4], [7], [2, 6]],
      [[0], [3], [5], [1, 4], [7], [2, 6]],
      [[0, 3, 5], [1, 4], [7], [2, 6]],
      [[0], [3], [5], [1], [4, 7], [2, 6]],
      [[0, 3, 5], [1], [4, 7], [2, 6]],
      [[0], [3, 5], [1, 4, 7], [2, 6]],
      [[0, 3, 5], [1, 4, 7], [2, 6]]]) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 5, 4, 2, 7, 6] = [[[0], [3], [1, 5], [4], [2, 7], [6]]]) = true) := by decide +kernel

theorem checked510 : fastSearch 0 9 [5, 3, 0, 1, 7, 4, 6, 2] = out510 :=
  of_decide_eq_true checkedBatch510.1

theorem checked511 : fastSearch 0 9 [0, 5, 3, 7, 4, 1, 6, 2] = out511 :=
  of_decide_eq_true checkedBatch510.2.1

theorem checked512 : fastSearch 0 9 [5, 3, 0, 7, 4, 1, 6, 2] = out512 :=
  of_decide_eq_true checkedBatch510.2.2.1

theorem next513 : fastNext 0 [0, 3, 5, 1, 4, 7, 2, 6] = [[[0], [3, 5], [1, 4], [7], [2], [6]], [[0], [3, 5], [1], [4, 7], [2], [6]], [[0], [3], [5], [1, 4, 7], [2], [6]], [[0, 3], [5], [1, 4, 7], [2], [6]], [[0, 3, 5], [1, 4, 7], [2], [6]], [[0], [3, 5], [1], [4], [7], [2, 6]], [[0], [3], [5], [1, 4], [7], [2, 6]], [[0, 3, 5], [1, 4], [7], [2, 6]], [[0], [3], [5], [1], [4, 7], [2, 6]], [[0, 3, 5], [1], [4, 7], [2, 6]], [[0], [3, 5], [1, 4, 7], [2, 6]], [[0, 3, 5], [1, 4, 7], [2, 6]]] :=
  of_decide_eq_true checkedBatch510.2.2.2.1

theorem next514 : fastNext 0 [0, 3, 1, 5, 4, 2, 7, 6] = [[[0], [3], [1, 5], [4], [2, 7], [6]]] :=
  of_decide_eq_true checkedBatch510.2.2.2.2

def out515 : List Schedule := []

def out516 : List Schedule := []

def out517 : List Schedule := []

def out518 : List Schedule := []

def out519 : List Schedule := []

private theorem checkedBatch515 :
    (decide (fastSearch 0 11 [3, 0, 5, 1, 4, 2, 7, 6] = out515) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 1, 5, 2, 7, 6, 4] = out516) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 1, 5, 2, 7, 6, 4] = out517) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 1, 5, 7, 6, 4, 2] = out518) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 5, 1, 7, 6, 4, 2] = out519) = true) := by decide +kernel

theorem checked515 : fastSearch 0 11 [3, 0, 5, 1, 4, 2, 7, 6] = out515 :=
  of_decide_eq_true checkedBatch515.1

theorem checked516 : fastSearch 0 11 [0, 3, 1, 5, 2, 7, 6, 4] = out516 :=
  of_decide_eq_true checkedBatch515.2.1

theorem checked517 : fastSearch 0 11 [3, 0, 1, 5, 2, 7, 6, 4] = out517 :=
  of_decide_eq_true checkedBatch515.2.2.1

theorem checked518 : fastSearch 0 11 [3, 0, 1, 5, 7, 6, 4, 2] = out518 :=
  of_decide_eq_true checkedBatch515.2.2.2.1

theorem checked519 : fastSearch 0 11 [3, 0, 5, 1, 7, 6, 4, 2] = out519 :=
  of_decide_eq_true checkedBatch515.2.2.2.2

end MarkedDeterminantCoverage0
