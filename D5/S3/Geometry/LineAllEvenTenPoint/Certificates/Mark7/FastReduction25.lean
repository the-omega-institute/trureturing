/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction25
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction25.checked500
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out500 : List Schedule := []

def out501 : List Schedule := []

def out502 : List Schedule := []

def out504 : List Schedule := []

private theorem checkedBatch500 :
    (decide (fastSearch 7 8 [4, 2, 5, 6, 0, 7, 3, 1] = out500) = true) ∧
    (decide (fastSearch 7 8 [2, 5, 4, 6, 0, 7, 3, 1] = out501) = true) ∧
    (decide (fastSearch 7 8 [5, 4, 2, 6, 0, 7, 3, 1] = out502) = true) ∧
    (decide (fastNext 7 [2, 4, 5, 0, 6, 1, 3, 7] = [[[2, 4, 5], [0], [6], [1], [3], [7]],
      [[2, 4], [5], [0, 6], [1], [3], [7]],
      [[2], [4, 5], [0, 6], [1], [3], [7]],
      [[2, 4], [5], [0], [6], [1, 3], [7]],
      [[2], [4, 5], [0], [6], [1, 3], [7]],
      [[2], [4], [5], [0, 6], [1, 3], [7]],
      [[2, 4, 5], [0, 6], [1, 3], [7]],
      [[2, 4, 5], [0], [6], [1], [3, 7]],
      [[2, 4, 5], [0], [6], [1, 3, 7]],
      [[2, 4], [5], [0, 6], [1, 3, 7]],
      [[2], [4, 5], [0, 6], [1, 3, 7]],
      [[2, 4, 5], [0, 6], [1, 3, 7]]]) = true) ∧
    (decide (fastSearch 7 9 [4, 2, 5, 0, 6, 1, 7, 3] = out504) = true) := by decide +kernel

theorem checked500 : fastSearch 7 8 [4, 2, 5, 6, 0, 7, 3, 1] = out500 :=
  of_decide_eq_true checkedBatch500.1

theorem checked501 : fastSearch 7 8 [2, 5, 4, 6, 0, 7, 3, 1] = out501 :=
  of_decide_eq_true checkedBatch500.2.1

theorem checked502 : fastSearch 7 8 [5, 4, 2, 6, 0, 7, 3, 1] = out502 :=
  of_decide_eq_true checkedBatch500.2.2.1

theorem next503 : fastNext 7 [2, 4, 5, 0, 6, 1, 3, 7] = [[[2, 4, 5], [0], [6], [1], [3], [7]], [[2, 4], [5], [0, 6], [1], [3], [7]], [[2], [4, 5], [0, 6], [1], [3], [7]], [[2, 4], [5], [0], [6], [1, 3], [7]], [[2], [4, 5], [0], [6], [1, 3], [7]], [[2], [4], [5], [0, 6], [1, 3], [7]], [[2, 4, 5], [0, 6], [1, 3], [7]], [[2, 4, 5], [0], [6], [1], [3, 7]], [[2, 4, 5], [0], [6], [1, 3, 7]], [[2, 4], [5], [0, 6], [1, 3, 7]], [[2], [4, 5], [0, 6], [1, 3, 7]], [[2, 4, 5], [0, 6], [1, 3, 7]]] :=
  of_decide_eq_true checkedBatch500.2.2.2.1

theorem checked504 : fastSearch 7 9 [4, 2, 5, 0, 6, 1, 7, 3] = out504 :=
  of_decide_eq_true checkedBatch500.2.2.2.2

def out506 : List Schedule := []

def out507 : List Schedule := []

def out508 : List Schedule := []

def out509 : List Schedule := []

private theorem checkedBatch505 :
    (decide (fastNext 7 [2, 4, 0, 5, 1, 6, 3, 7] = [[[2, 4], [0, 5], [1], [6], [3], [7]],
      [[2, 4], [0], [5], [1, 6], [3], [7]],
      [[2], [4], [0, 5], [1, 6], [3], [7]],
      [[2, 4], [0, 5], [1, 6], [3, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 5, 1, 0, 6, 3, 7] = out506) = true) ∧
    (decide (fastSearch 7 10 [2, 4, 5, 1, 0, 3, 7, 6] = out507) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 1, 0, 5, 7, 6, 3] = out508) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 0, 5, 1, 7, 6, 3] = out509) = true) := by decide +kernel

theorem next505 : fastNext 7 [2, 4, 0, 5, 1, 6, 3, 7] = [[[2, 4], [0, 5], [1], [6], [3], [7]], [[2, 4], [0], [5], [1, 6], [3], [7]], [[2], [4], [0, 5], [1, 6], [3], [7]], [[2, 4], [0, 5], [1, 6], [3, 7]]] :=
  of_decide_eq_true checkedBatch505.1

theorem checked506 : fastSearch 7 10 [4, 2, 5, 1, 0, 6, 3, 7] = out506 :=
  of_decide_eq_true checkedBatch505.2.1

theorem checked507 : fastSearch 7 10 [2, 4, 5, 1, 0, 3, 7, 6] = out507 :=
  of_decide_eq_true checkedBatch505.2.2.1

theorem checked508 : fastSearch 7 10 [4, 2, 1, 0, 5, 7, 6, 3] = out508 :=
  of_decide_eq_true checkedBatch505.2.2.2.1

theorem checked509 : fastSearch 7 10 [4, 2, 0, 5, 1, 7, 6, 3] = out509 :=
  of_decide_eq_true checkedBatch505.2.2.2.2

def out510 : List Schedule := []

def out511 : List Schedule := []

def out513 : List Schedule := []

def out514 : List Schedule := []

private theorem checkedBatch510 :
    (decide (fastSearch 7 10 [2, 4, 5, 1, 0, 7, 6, 3] = out510) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 5, 1, 0, 7, 6, 3] = out511) = true) ∧
    (decide (fastNext 7 [2, 4, 0, 1, 5, 3, 6, 7] = [[[2, 4], [0, 1], [5], [3], [6], [7]],
      [[2, 4], [0], [1, 5], [3], [6], [7]],
      [[2], [4], [0, 1, 5], [3], [6], [7]],
      [[2, 4], [0], [1], [5], [3, 6], [7]],
      [[2], [4], [0, 1], [5], [3, 6], [7]],
      [[2], [4], [0], [1, 5], [3, 6], [7]],
      [[2, 4], [0, 1, 5], [3, 6], [7]],
      [[2], [4], [0, 1, 5], [3], [6, 7]],
      [[2, 4], [0, 1], [5], [3, 6, 7]],
      [[2, 4], [0], [1, 5], [3, 6, 7]],
      [[2], [4], [0, 1, 5], [3, 6, 7]],
      [[2, 4], [0, 1, 5], [3, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 4, 5, 3, 1, 6, 7] = out513) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 1, 0, 3, 6, 5, 7] = out514) = true) := by decide +kernel

theorem checked510 : fastSearch 7 10 [2, 4, 5, 1, 0, 7, 6, 3] = out510 :=
  of_decide_eq_true checkedBatch510.1

theorem checked511 : fastSearch 7 10 [4, 2, 5, 1, 0, 7, 6, 3] = out511 :=
  of_decide_eq_true checkedBatch510.2.1

theorem next512 : fastNext 7 [2, 4, 0, 1, 5, 3, 6, 7] = [[[2, 4], [0, 1], [5], [3], [6], [7]], [[2, 4], [0], [1, 5], [3], [6], [7]], [[2], [4], [0, 1, 5], [3], [6], [7]], [[2, 4], [0], [1], [5], [3, 6], [7]], [[2], [4], [0, 1], [5], [3, 6], [7]], [[2], [4], [0], [1, 5], [3, 6], [7]], [[2, 4], [0, 1, 5], [3, 6], [7]], [[2], [4], [0, 1, 5], [3], [6, 7]], [[2, 4], [0, 1], [5], [3, 6, 7]], [[2, 4], [0], [1, 5], [3, 6, 7]], [[2], [4], [0, 1, 5], [3, 6, 7]], [[2, 4], [0, 1, 5], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch510.2.2.1

theorem checked513 : fastSearch 7 11 [2, 0, 4, 5, 3, 1, 6, 7] = out513 :=
  of_decide_eq_true checkedBatch510.2.2.2.1

theorem checked514 : fastSearch 7 10 [4, 2, 1, 0, 3, 6, 5, 7] = out514 :=
  of_decide_eq_true checkedBatch510.2.2.2.2

def out515 : List Schedule := []

def out516 : List Schedule := []

def out517 : List Schedule := []

def out518 : List Schedule := []

def out519 : List Schedule := []

private theorem checkedBatch515 :
    (decide (fastSearch 7 10 [2, 4, 3, 1, 0, 6, 5, 7] = out515) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 0, 1, 6, 3, 5, 7] = out516) = true) ∧
    (decide (fastSearch 7 10 [2, 4, 0, 6, 3, 1, 5, 7] = out517) = true) ∧
    (decide (fastSearch 7 10 [2, 4, 3, 1, 0, 6, 7, 5] = out518) = true) ∧
    (decide (fastSearch 7 10 [2, 4, 0, 6, 3, 1, 7, 5] = out519) = true) := by decide +kernel

theorem checked515 : fastSearch 7 10 [2, 4, 3, 1, 0, 6, 5, 7] = out515 :=
  of_decide_eq_true checkedBatch515.1

theorem checked516 : fastSearch 7 10 [4, 2, 0, 1, 6, 3, 5, 7] = out516 :=
  of_decide_eq_true checkedBatch515.2.1

theorem checked517 : fastSearch 7 10 [2, 4, 0, 6, 3, 1, 5, 7] = out517 :=
  of_decide_eq_true checkedBatch515.2.2.1

theorem checked518 : fastSearch 7 10 [2, 4, 3, 1, 0, 6, 7, 5] = out518 :=
  of_decide_eq_true checkedBatch515.2.2.2.1

theorem checked519 : fastSearch 7 10 [2, 4, 0, 6, 3, 1, 7, 5] = out519 :=
  of_decide_eq_true checkedBatch515.2.2.2.2

end MarkedDeterminantCoverage7
