/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction75
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction75.checked1500
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1500 : List Schedule := []

def out1501 : List Schedule := []

def out1502 : List Schedule := []

def out1503 : List Schedule := []

def out1504 : List Schedule := []

private theorem checkedBatch1500 :
    (decide (fastSearch 7 9 [4, 3, 0, 6, 1, 5, 7, 2] = out1500) = true) ∧
    (decide (fastSearch 7 9 [0, 6, 4, 3, 1, 5, 7, 2] = out1501) = true) ∧
    (decide (fastSearch 7 9 [6, 4, 3, 0, 1, 5, 7, 2] = out1502) = true) ∧
    (decide (fastSearch 7 9 [3, 0, 6, 4, 5, 1, 7, 2] = out1503) = true) ∧
    (decide (fastSearch 7 9 [6, 4, 3, 0, 5, 1, 7, 2] = out1504) = true) := by decide +kernel

theorem checked1500 : fastSearch 7 9 [4, 3, 0, 6, 1, 5, 7, 2] = out1500 :=
  of_decide_eq_true checkedBatch1500.1

theorem checked1501 : fastSearch 7 9 [0, 6, 4, 3, 1, 5, 7, 2] = out1501 :=
  of_decide_eq_true checkedBatch1500.2.1

theorem checked1502 : fastSearch 7 9 [6, 4, 3, 0, 1, 5, 7, 2] = out1502 :=
  of_decide_eq_true checkedBatch1500.2.2.1

theorem checked1503 : fastSearch 7 9 [3, 0, 6, 4, 5, 1, 7, 2] = out1503 :=
  of_decide_eq_true checkedBatch1500.2.2.2.1

theorem checked1504 : fastSearch 7 9 [6, 4, 3, 0, 5, 1, 7, 2] = out1504 :=
  of_decide_eq_true checkedBatch1500.2.2.2.2

def out1506 : List Schedule := []

def out1507 : List Schedule := []

def out1508 : List Schedule := []

def out1509 : List Schedule := []

private theorem checkedBatch1505 :
    (decide (fastNext 7 [0, 3, 4, 6, 1, 5, 2, 7] = [[[0, 3, 4], [6], [1], [5], [2], [7]],
      [[0, 3], [4, 6], [1], [5], [2], [7]],
      [[0], [3, 4, 6], [1], [5], [2], [7]],
      [[0, 3], [4], [6], [1, 5], [2], [7]],
      [[0], [3, 4], [6], [1, 5], [2], [7]],
      [[0], [3], [4, 6], [1, 5], [2], [7]],
      [[0, 3, 4], [6], [1], [5], [2, 7]],
      [[0], [3, 4, 6], [1], [5], [2, 7]],
      [[0, 3, 4, 6], [1], [5], [2, 7]],
      [[0, 3], [4, 6], [1, 5], [2, 7]],
      [[0, 3, 4, 6], [1, 5], [2, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [4, 3, 0, 6, 1, 5, 2, 7] = out1506) = true) ∧
    (decide (fastSearch 7 10 [4, 3, 0, 1, 6, 2, 7, 5] = out1507) = true) ∧
    (decide (fastSearch 7 10 [4, 3, 0, 1, 6, 7, 5, 2] = out1508) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 4, 6, 1, 7, 5, 2] = out1509) = true) := by decide +kernel

theorem next1505 : fastNext 7 [0, 3, 4, 6, 1, 5, 2, 7] = [[[0, 3, 4], [6], [1], [5], [2], [7]], [[0, 3], [4, 6], [1], [5], [2], [7]], [[0], [3, 4, 6], [1], [5], [2], [7]], [[0, 3], [4], [6], [1, 5], [2], [7]], [[0], [3, 4], [6], [1, 5], [2], [7]], [[0], [3], [4, 6], [1, 5], [2], [7]], [[0, 3, 4], [6], [1], [5], [2, 7]], [[0], [3, 4, 6], [1], [5], [2, 7]], [[0, 3, 4, 6], [1], [5], [2, 7]], [[0, 3], [4, 6], [1, 5], [2, 7]], [[0, 3, 4, 6], [1, 5], [2, 7]]] :=
  of_decide_eq_true checkedBatch1505.1

theorem checked1506 : fastSearch 7 10 [4, 3, 0, 6, 1, 5, 2, 7] = out1506 :=
  of_decide_eq_true checkedBatch1505.2.1

theorem checked1507 : fastSearch 7 10 [4, 3, 0, 1, 6, 2, 7, 5] = out1507 :=
  of_decide_eq_true checkedBatch1505.2.2.1

theorem checked1508 : fastSearch 7 10 [4, 3, 0, 1, 6, 7, 5, 2] = out1508 :=
  of_decide_eq_true checkedBatch1505.2.2.2.1

theorem checked1509 : fastSearch 7 10 [3, 0, 4, 6, 1, 7, 5, 2] = out1509 :=
  of_decide_eq_true checkedBatch1505.2.2.2.2

def out1510 : List Schedule := []

def out1511 : List Schedule := []

def out1513 : List Schedule := []

private theorem checkedBatch1510 :
    (decide (fastSearch 7 10 [0, 4, 3, 6, 1, 7, 5, 2] = out1510) = true) ∧
    (decide (fastSearch 7 10 [4, 3, 0, 6, 1, 7, 5, 2] = out1511) = true) ∧
    (decide (fastNext 7 [0, 3, 4, 1, 6, 2, 5, 7] = [[[0, 3, 4], [1], [6], [2], [5], [7]],
      [[0, 3], [4], [1, 6], [2], [5], [7]],
      [[0], [3, 4], [1, 6], [2], [5], [7]],
      [[0, 3], [4], [1], [6], [2, 5], [7]],
      [[0], [3, 4], [1], [6], [2, 5], [7]],
      [[0], [3], [4], [1, 6], [2, 5], [7]],
      [[0, 3, 4], [1, 6], [2, 5], [7]],
      [[0, 3, 4], [1], [6], [2], [5, 7]],
      [[0, 3, 4], [1], [6], [2, 5, 7]],
      [[0, 3], [4], [1, 6], [2, 5, 7]],
      [[0], [3, 4], [1, 6], [2, 5, 7]],
      [[0, 3, 4], [1, 6], [2, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [3, 0, 4, 1, 6, 2, 7, 5] = out1513) = true) ∧
    (decide (fastNext 7 [0, 3, 1, 4, 2, 6, 5, 7] = [[[0, 3], [1, 4], [2], [6], [5], [7]],
      [[0, 3], [1], [4], [2, 6], [5], [7]],
      [[0], [3], [1, 4], [2, 6], [5], [7]],
      [[0, 3], [1, 4], [2, 6], [5, 7]]]) = true) := by decide +kernel

theorem checked1510 : fastSearch 7 10 [0, 4, 3, 6, 1, 7, 5, 2] = out1510 :=
  of_decide_eq_true checkedBatch1510.1

theorem checked1511 : fastSearch 7 10 [4, 3, 0, 6, 1, 7, 5, 2] = out1511 :=
  of_decide_eq_true checkedBatch1510.2.1

theorem next1512 : fastNext 7 [0, 3, 4, 1, 6, 2, 5, 7] = [[[0, 3, 4], [1], [6], [2], [5], [7]], [[0, 3], [4], [1, 6], [2], [5], [7]], [[0], [3, 4], [1, 6], [2], [5], [7]], [[0, 3], [4], [1], [6], [2, 5], [7]], [[0], [3, 4], [1], [6], [2, 5], [7]], [[0], [3], [4], [1, 6], [2, 5], [7]], [[0, 3, 4], [1, 6], [2, 5], [7]], [[0, 3, 4], [1], [6], [2], [5, 7]], [[0, 3, 4], [1], [6], [2, 5, 7]], [[0, 3], [4], [1, 6], [2, 5, 7]], [[0], [3, 4], [1, 6], [2, 5, 7]], [[0, 3, 4], [1, 6], [2, 5, 7]]] :=
  of_decide_eq_true checkedBatch1510.2.2.1

theorem checked1513 : fastSearch 7 11 [3, 0, 4, 1, 6, 2, 7, 5] = out1513 :=
  of_decide_eq_true checkedBatch1510.2.2.2.1

theorem next1514 : fastNext 7 [0, 3, 1, 4, 2, 6, 5, 7] = [[[0, 3], [1, 4], [2], [6], [5], [7]], [[0, 3], [1], [4], [2, 6], [5], [7]], [[0], [3], [1, 4], [2, 6], [5], [7]], [[0, 3], [1, 4], [2, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch1510.2.2.2.2

def out1515 : List Schedule := []

def out1516 : List Schedule := []

def out1517 : List Schedule := []

def out1518 : List Schedule := []

def out1519 : List Schedule := []

private theorem checkedBatch1515 :
    (decide (fastSearch 7 11 [3, 0, 2, 1, 6, 4, 5, 7] = out1515) = true) ∧
    (decide (fastSearch 7 10 [3, 6, 1, 0, 2, 4, 5, 7] = out1516) = true) ∧
    (decide (fastSearch 7 9 [3, 6, 0, 4, 1, 2, 5, 7] = out1517) = true) ∧
    (decide (fastSearch 7 9 [3, 6, 0, 1, 4, 5, 2, 7] = out1518) = true) ∧
    (decide (fastSearch 7 9 [3, 6, 0, 4, 1, 7, 5, 2] = out1519) = true) := by decide +kernel

theorem checked1515 : fastSearch 7 11 [3, 0, 2, 1, 6, 4, 5, 7] = out1515 :=
  of_decide_eq_true checkedBatch1515.1

theorem checked1516 : fastSearch 7 10 [3, 6, 1, 0, 2, 4, 5, 7] = out1516 :=
  of_decide_eq_true checkedBatch1515.2.1

theorem checked1517 : fastSearch 7 9 [3, 6, 0, 4, 1, 2, 5, 7] = out1517 :=
  of_decide_eq_true checkedBatch1515.2.2.1

theorem checked1518 : fastSearch 7 9 [3, 6, 0, 1, 4, 5, 2, 7] = out1518 :=
  of_decide_eq_true checkedBatch1515.2.2.2.1

theorem checked1519 : fastSearch 7 9 [3, 6, 0, 4, 1, 7, 5, 2] = out1519 :=
  of_decide_eq_true checkedBatch1515.2.2.2.2

end MarkedDeterminantCoverage7
