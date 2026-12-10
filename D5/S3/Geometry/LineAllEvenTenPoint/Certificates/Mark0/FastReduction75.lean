/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction75
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction75.checked1500
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1500 : List Schedule := []

def out1501 : List Schedule := []

def out1502 : List Schedule := []

def out1503 : List Schedule := []

def out1504 : List Schedule := []

private theorem checkedBatch1500 :
    (decide (fastSearch 0 10 [5, 4, 1, 0, 2, 7, 6, 3] = out1500) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 4, 1, 7, 2, 6, 3] = out1501) = true) ∧
    (decide (fastSearch 0 9 [0, 1, 7, 5, 4, 2, 6, 3] = out1502) = true) ∧
    (decide (fastSearch 0 9 [1, 0, 7, 5, 4, 2, 6, 3] = out1503) = true) ∧
    (decide (fastSearch 0 9 [7, 5, 4, 1, 0, 2, 6, 3] = out1504) = true) := by decide +kernel

theorem checked1500 : fastSearch 0 10 [5, 4, 1, 0, 2, 7, 6, 3] = out1500 :=
  of_decide_eq_true checkedBatch1500.1

theorem checked1501 : fastSearch 0 9 [0, 5, 4, 1, 7, 2, 6, 3] = out1501 :=
  of_decide_eq_true checkedBatch1500.2.1

theorem checked1502 : fastSearch 0 9 [0, 1, 7, 5, 4, 2, 6, 3] = out1502 :=
  of_decide_eq_true checkedBatch1500.2.2.1

theorem checked1503 : fastSearch 0 9 [1, 0, 7, 5, 4, 2, 6, 3] = out1503 :=
  of_decide_eq_true checkedBatch1500.2.2.2.1

theorem checked1504 : fastSearch 0 9 [7, 5, 4, 1, 0, 2, 6, 3] = out1504 :=
  of_decide_eq_true checkedBatch1500.2.2.2.2

def out1505 : List Schedule := []

def out1506 : List Schedule := []

def out1507 : List Schedule := []

def out1508 : List Schedule := []

def out1509 : List Schedule := []

private theorem checkedBatch1505 :
    (decide (fastSearch 0 9 [0, 4, 1, 5, 7, 6, 2, 3] = out1505) = true) ∧
    (decide (fastSearch 0 9 [0, 1, 5, 4, 7, 6, 2, 3] = out1506) = true) ∧
    (decide (fastSearch 0 9 [5, 4, 1, 0, 7, 6, 2, 3] = out1507) = true) ∧
    (decide (fastSearch 0 9 [0, 1, 4, 7, 5, 6, 2, 3] = out1508) = true) ∧
    (decide (fastSearch 0 9 [4, 1, 0, 7, 5, 6, 2, 3] = out1509) = true) := by decide +kernel

theorem checked1505 : fastSearch 0 9 [0, 4, 1, 5, 7, 6, 2, 3] = out1505 :=
  of_decide_eq_true checkedBatch1505.1

theorem checked1506 : fastSearch 0 9 [0, 1, 5, 4, 7, 6, 2, 3] = out1506 :=
  of_decide_eq_true checkedBatch1505.2.1

theorem checked1507 : fastSearch 0 9 [5, 4, 1, 0, 7, 6, 2, 3] = out1507 :=
  of_decide_eq_true checkedBatch1505.2.2.1

theorem checked1508 : fastSearch 0 9 [0, 1, 4, 7, 5, 6, 2, 3] = out1508 :=
  of_decide_eq_true checkedBatch1505.2.2.2.1

theorem checked1509 : fastSearch 0 9 [4, 1, 0, 7, 5, 6, 2, 3] = out1509 :=
  of_decide_eq_true checkedBatch1505.2.2.2.2

def out1510 : List Schedule := []

def out1512 : List Schedule := []

def out1513 : List Schedule := []

def out1514 : List Schedule := []

private theorem checkedBatch1510 :
    (decide (fastSearch 0 9 [7, 5, 4, 1, 0, 6, 2, 3] = out1510) = true) ∧
    (decide (fastNext 0 [0, 1, 4, 5, 7, 2, 6, 3] = [[[0], [1, 4, 5], [7], [2], [6], [3]],
      [[0], [1, 4], [5, 7], [2], [6], [3]],
      [[0], [1], [4, 5, 7], [2], [6], [3]],
      [[0, 1], [4, 5, 7], [2], [6], [3]],
      [[0, 1, 4, 5, 7], [2], [6], [3]],
      [[0], [1, 4], [5], [7], [2, 6], [3]],
      [[0], [1], [4, 5], [7], [2, 6], [3]],
      [[0, 1, 4, 5], [7], [2, 6], [3]],
      [[0], [1], [4], [5, 7], [2, 6], [3]],
      [[0, 1, 4], [5, 7], [2, 6], [3]],
      [[0, 1, 4, 5, 7], [2, 6], [3]]]) = true) ∧
    (decide (fastSearch 0 10 [4, 1, 0, 5, 7, 2, 6, 3] = out1512) = true) ∧
    (decide (fastSearch 0 10 [1, 0, 5, 4, 7, 2, 6, 3] = out1513) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 4, 1, 7, 2, 6, 3] = out1514) = true) := by decide +kernel

theorem checked1510 : fastSearch 0 9 [7, 5, 4, 1, 0, 6, 2, 3] = out1510 :=
  of_decide_eq_true checkedBatch1510.1

theorem next1511 : fastNext 0 [0, 1, 4, 5, 7, 2, 6, 3] = [[[0], [1, 4, 5], [7], [2], [6], [3]], [[0], [1, 4], [5, 7], [2], [6], [3]], [[0], [1], [4, 5, 7], [2], [6], [3]], [[0, 1], [4, 5, 7], [2], [6], [3]], [[0, 1, 4, 5, 7], [2], [6], [3]], [[0], [1, 4], [5], [7], [2, 6], [3]], [[0], [1], [4, 5], [7], [2, 6], [3]], [[0, 1, 4, 5], [7], [2, 6], [3]], [[0], [1], [4], [5, 7], [2, 6], [3]], [[0, 1, 4], [5, 7], [2, 6], [3]], [[0, 1, 4, 5, 7], [2, 6], [3]]] :=
  of_decide_eq_true checkedBatch1510.2.1

theorem checked1512 : fastSearch 0 10 [4, 1, 0, 5, 7, 2, 6, 3] = out1512 :=
  of_decide_eq_true checkedBatch1510.2.2.1

theorem checked1513 : fastSearch 0 10 [1, 0, 5, 4, 7, 2, 6, 3] = out1513 :=
  of_decide_eq_true checkedBatch1510.2.2.2.1

theorem checked1514 : fastSearch 0 10 [0, 5, 4, 1, 7, 2, 6, 3] = out1514 :=
  of_decide_eq_true checkedBatch1510.2.2.2.2

def out1515 : List Schedule := []

def out1517 : List Schedule := []

def out1519 : List Schedule := []

private theorem checkedBatch1515 :
    (decide (fastSearch 0 10 [5, 4, 1, 0, 7, 2, 6, 3] = out1515) = true) ∧
    (decide (fastNext 0 [0, 1, 4, 5, 2, 7, 3, 6] = [[[0], [1, 4, 5], [2], [7], [3], [6]],
      [[0], [1, 4], [5], [2, 7], [3], [6]],
      [[0], [1], [4, 5], [2, 7], [3], [6]],
      [[0, 1, 4, 5], [2, 7], [3], [6]],
      [[0], [1, 4], [5], [2], [7], [3, 6]],
      [[0], [1], [4, 5], [2], [7], [3, 6]],
      [[0, 1, 4, 5], [2], [7], [3, 6]],
      [[0], [1], [4], [5], [2, 7], [3, 6]],
      [[0, 1, 4], [5], [2, 7], [3, 6]],
      [[0, 1], [4, 5], [2, 7], [3, 6]],
      [[0], [1, 4, 5], [2, 7], [3, 6]],
      [[0, 1, 4, 5], [2, 7], [3, 6]]]) = true) ∧
    (decide (fastSearch 0 11 [4, 1, 0, 5, 2, 7, 3, 6] = out1517) = true) ∧
    (decide (fastNext 0 [0, 1, 4, 2, 5, 3, 7, 6] = [[[0], [1, 4], [2, 5], [3], [7], [6]],
      [[0], [1, 4], [2], [5], [3, 7], [6]],
      [[0], [1], [4], [2, 5], [3, 7], [6]],
      [[0, 1, 4], [2, 5], [3, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 12 [4, 2, 1, 0, 5, 3, 7, 6] = out1519) = true) := by decide +kernel

theorem checked1515 : fastSearch 0 10 [5, 4, 1, 0, 7, 2, 6, 3] = out1515 :=
  of_decide_eq_true checkedBatch1515.1

theorem next1516 : fastNext 0 [0, 1, 4, 5, 2, 7, 3, 6] = [[[0], [1, 4, 5], [2], [7], [3], [6]], [[0], [1, 4], [5], [2, 7], [3], [6]], [[0], [1], [4, 5], [2, 7], [3], [6]], [[0, 1, 4, 5], [2, 7], [3], [6]], [[0], [1, 4], [5], [2], [7], [3, 6]], [[0], [1], [4, 5], [2], [7], [3, 6]], [[0, 1, 4, 5], [2], [7], [3, 6]], [[0], [1], [4], [5], [2, 7], [3, 6]], [[0, 1, 4], [5], [2, 7], [3, 6]], [[0, 1], [4, 5], [2, 7], [3, 6]], [[0], [1, 4, 5], [2, 7], [3, 6]], [[0, 1, 4, 5], [2, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch1515.2.1

theorem checked1517 : fastSearch 0 11 [4, 1, 0, 5, 2, 7, 3, 6] = out1517 :=
  of_decide_eq_true checkedBatch1515.2.2.1

theorem next1518 : fastNext 0 [0, 1, 4, 2, 5, 3, 7, 6] = [[[0], [1, 4], [2, 5], [3], [7], [6]], [[0], [1, 4], [2], [5], [3, 7], [6]], [[0], [1], [4], [2, 5], [3, 7], [6]], [[0, 1, 4], [2, 5], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch1515.2.2.2.1

theorem checked1519 : fastSearch 0 12 [4, 2, 1, 0, 5, 3, 7, 6] = out1519 :=
  of_decide_eq_true checkedBatch1515.2.2.2.2

end MarkedDeterminantCoverage0
