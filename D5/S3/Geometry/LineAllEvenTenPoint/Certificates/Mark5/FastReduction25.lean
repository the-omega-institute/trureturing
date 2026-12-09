/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction25
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction25.checked500
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out500 : List Schedule := []

def out502 : List Schedule := []

def out503 : List Schedule := []

def out504 : List Schedule := []

private theorem checkedBatch500 :
    (decide (fastSearch 5 12 [3, 1, 0, 7, 5, 4, 2, 6] = out500) = true) ∧
    (decide (fastNext 5 [0, 1, 3, 2, 4, 5, 7, 6] = [[[0, 1, 3], [2], [4], [5], [7], [6]],
      [[0, 1], [3], [2, 4], [5], [7], [6]],
      [[0], [1, 3], [2, 4], [5], [7], [6]],
      [[0, 1, 3], [2], [4, 5], [7], [6]],
      [[0, 1, 3], [2, 4, 5], [7], [6]],
      [[0, 1, 3], [2], [4], [5, 7], [6]],
      [[0], [1], [3], [2], [4, 5, 7], [6]],
      [[0, 1, 3], [2], [4, 5, 7], [6]],
      [[0, 1], [3], [2, 4, 5, 7], [6]],
      [[0], [1, 3], [2, 4, 5, 7], [6]],
      [[0, 1, 3], [2, 4, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 5 12 [0, 4, 2, 1, 3, 5, 7, 6] = out502) = true) ∧
    (decide (fastSearch 5 12 [2, 1, 0, 4, 5, 3, 7, 6] = out503) = true) ∧
    (decide (fastSearch 5 12 [0, 4, 2, 1, 5, 3, 7, 6] = out504) = true) := by decide +kernel

theorem checked500 : fastSearch 5 12 [3, 1, 0, 7, 5, 4, 2, 6] = out500 :=
  of_decide_eq_true checkedBatch500.1

theorem next501 : fastNext 5 [0, 1, 3, 2, 4, 5, 7, 6] = [[[0, 1, 3], [2], [4], [5], [7], [6]], [[0, 1], [3], [2, 4], [5], [7], [6]], [[0], [1, 3], [2, 4], [5], [7], [6]], [[0, 1, 3], [2], [4, 5], [7], [6]], [[0, 1, 3], [2, 4, 5], [7], [6]], [[0, 1, 3], [2], [4], [5, 7], [6]], [[0], [1], [3], [2], [4, 5, 7], [6]], [[0, 1, 3], [2], [4, 5, 7], [6]], [[0, 1], [3], [2, 4, 5, 7], [6]], [[0], [1, 3], [2, 4, 5, 7], [6]], [[0, 1, 3], [2, 4, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch500.2.1

theorem checked502 : fastSearch 5 12 [0, 4, 2, 1, 3, 5, 7, 6] = out502 :=
  of_decide_eq_true checkedBatch500.2.2.1

theorem checked503 : fastSearch 5 12 [2, 1, 0, 4, 5, 3, 7, 6] = out503 :=
  of_decide_eq_true checkedBatch500.2.2.2.1

theorem checked504 : fastSearch 5 12 [0, 4, 2, 1, 5, 3, 7, 6] = out504 :=
  of_decide_eq_true checkedBatch500.2.2.2.2

def out505 : List Schedule := []

def out506 : List Schedule := []

def out507 : List Schedule := []

def out508 : List Schedule := []

def out509 : List Schedule := []

private theorem checkedBatch505 :
    (decide (fastSearch 5 12 [4, 2, 1, 0, 5, 3, 7, 6] = out505) = true) ∧
    (decide (fastSearch 5 12 [2, 1, 0, 4, 3, 7, 5, 6] = out506) = true) ∧
    (decide (fastSearch 5 11 [4, 0, 2, 3, 1, 7, 5, 6] = out507) = true) ∧
    (decide (fastSearch 5 11 [4, 0, 2, 1, 7, 3, 5, 6] = out508) = true) ∧
    (decide (fastSearch 5 11 [0, 4, 2, 7, 3, 1, 5, 6] = out509) = true) := by decide +kernel

theorem checked505 : fastSearch 5 12 [4, 2, 1, 0, 5, 3, 7, 6] = out505 :=
  of_decide_eq_true checkedBatch505.1

theorem checked506 : fastSearch 5 12 [2, 1, 0, 4, 3, 7, 5, 6] = out506 :=
  of_decide_eq_true checkedBatch505.2.1

theorem checked507 : fastSearch 5 11 [4, 0, 2, 3, 1, 7, 5, 6] = out507 :=
  of_decide_eq_true checkedBatch505.2.2.1

theorem checked508 : fastSearch 5 11 [4, 0, 2, 1, 7, 3, 5, 6] = out508 :=
  of_decide_eq_true checkedBatch505.2.2.2.1

theorem checked509 : fastSearch 5 11 [0, 4, 2, 7, 3, 1, 5, 6] = out509 :=
  of_decide_eq_true checkedBatch505.2.2.2.2

def out510 : List Schedule := []

def out512 : List Schedule := []

def out513 : List Schedule := []

def out514 : List Schedule := []

private theorem checkedBatch510 :
    (decide (fastSearch 5 11 [0, 4, 2, 7, 3, 1, 6, 5] = out510) = true) ∧
    (decide (fastNext 5 [0, 4, 2, 1, 3, 7, 5, 6] = [[[0, 4], [2], [1, 3], [7], [5], [6]],
      [[0, 4], [2], [1], [3, 7], [5], [6]],
      [[0], [4], [2], [1, 3, 7], [5], [6]],
      [[0], [4], [2], [1, 3, 7], [5, 6]]]) = true) ∧
    (decide (fastSearch 5 12 [4, 2, 1, 0, 3, 7, 5, 6] = out512) = true) ∧
    (decide (fastSearch 5 11 [2, 1, 0, 4, 7, 5, 3, 6] = out513) = true) ∧
    (decide (fastSearch 5 11 [0, 4, 2, 1, 7, 5, 3, 6] = out514) = true) := by decide +kernel

theorem checked510 : fastSearch 5 11 [0, 4, 2, 7, 3, 1, 6, 5] = out510 :=
  of_decide_eq_true checkedBatch510.1

theorem next511 : fastNext 5 [0, 4, 2, 1, 3, 7, 5, 6] = [[[0, 4], [2], [1, 3], [7], [5], [6]], [[0, 4], [2], [1], [3, 7], [5], [6]], [[0], [4], [2], [1, 3, 7], [5], [6]], [[0], [4], [2], [1, 3, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch510.2.1

theorem checked512 : fastSearch 5 12 [4, 2, 1, 0, 3, 7, 5, 6] = out512 :=
  of_decide_eq_true checkedBatch510.2.2.1

theorem checked513 : fastSearch 5 11 [2, 1, 0, 4, 7, 5, 3, 6] = out513 :=
  of_decide_eq_true checkedBatch510.2.2.2.1

theorem checked514 : fastSearch 5 11 [0, 4, 2, 1, 7, 5, 3, 6] = out514 :=
  of_decide_eq_true checkedBatch510.2.2.2.2

def out515 : List Schedule := []

def out516 : List Schedule := []

def out517 : List Schedule := []

def out518 : List Schedule := []

def out519 : List Schedule := []

private theorem checkedBatch515 :
    (decide (fastSearch 5 11 [1, 0, 2, 7, 4, 5, 3, 6] = out515) = true) ∧
    (decide (fastSearch 5 11 [0, 2, 1, 7, 4, 5, 3, 6] = out516) = true) ∧
    (decide (fastSearch 5 11 [0, 1, 7, 4, 2, 5, 3, 6] = out517) = true) ∧
    (decide (fastSearch 5 11 [7, 4, 2, 1, 0, 5, 3, 6] = out518) = true) ∧
    (decide (fastSearch 5 11 [1, 0, 2, 4, 7, 5, 6, 3] = out519) = true) := by decide +kernel

theorem checked515 : fastSearch 5 11 [1, 0, 2, 7, 4, 5, 3, 6] = out515 :=
  of_decide_eq_true checkedBatch515.1

theorem checked516 : fastSearch 5 11 [0, 2, 1, 7, 4, 5, 3, 6] = out516 :=
  of_decide_eq_true checkedBatch515.2.1

theorem checked517 : fastSearch 5 11 [0, 1, 7, 4, 2, 5, 3, 6] = out517 :=
  of_decide_eq_true checkedBatch515.2.2.1

theorem checked518 : fastSearch 5 11 [7, 4, 2, 1, 0, 5, 3, 6] = out518 :=
  of_decide_eq_true checkedBatch515.2.2.2.1

theorem checked519 : fastSearch 5 11 [1, 0, 2, 4, 7, 5, 6, 3] = out519 :=
  of_decide_eq_true checkedBatch515.2.2.2.2

end MarkedDeterminantCoverage5
