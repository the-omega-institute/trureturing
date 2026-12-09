/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction73
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction73.checked1460
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1460 : List Schedule := []

def out1461 : List Schedule := []

def out1462 : List Schedule := []

def out1463 : List Schedule := []

def out1464 : List Schedule := []

private theorem checkedBatch1460 :
    (decide (fastSearch 7 9 [4, 3, 6, 1, 0, 5, 2, 7] = out1460) = true) ∧
    (decide (fastSearch 7 9 [3, 4, 6, 1, 0, 2, 7, 5] = out1461) = true) ∧
    (decide (fastSearch 7 9 [4, 3, 1, 0, 6, 7, 5, 2] = out1462) = true) ∧
    (decide (fastSearch 7 9 [4, 3, 0, 6, 1, 7, 5, 2] = out1463) = true) ∧
    (decide (fastSearch 7 9 [3, 4, 6, 1, 0, 7, 5, 2] = out1464) = true) := by decide +kernel

theorem checked1460 : fastSearch 7 9 [4, 3, 6, 1, 0, 5, 2, 7] = out1460 :=
  of_decide_eq_true checkedBatch1460.1

theorem checked1461 : fastSearch 7 9 [3, 4, 6, 1, 0, 2, 7, 5] = out1461 :=
  of_decide_eq_true checkedBatch1460.2.1

theorem checked1462 : fastSearch 7 9 [4, 3, 1, 0, 6, 7, 5, 2] = out1462 :=
  of_decide_eq_true checkedBatch1460.2.2.1

theorem checked1463 : fastSearch 7 9 [4, 3, 0, 6, 1, 7, 5, 2] = out1463 :=
  of_decide_eq_true checkedBatch1460.2.2.2.1

theorem checked1464 : fastSearch 7 9 [3, 4, 6, 1, 0, 7, 5, 2] = out1464 :=
  of_decide_eq_true checkedBatch1460.2.2.2.2

def out1465 : List Schedule := []

def out1467 : List Schedule := []

def out1469 : List Schedule := []

private theorem checkedBatch1465 :
    (decide (fastSearch 7 9 [4, 3, 6, 1, 0, 7, 5, 2] = out1465) = true) ∧
    (decide (fastNext 7 [3, 4, 0, 1, 6, 2, 5, 7] = [[[3, 4], [0, 1], [6], [2], [5], [7]],
      [[3, 4], [0], [1, 6], [2], [5], [7]],
      [[3], [4], [0, 1, 6], [2], [5], [7]],
      [[3, 4], [0], [1], [6], [2, 5], [7]],
      [[3], [4], [0, 1], [6], [2, 5], [7]],
      [[3], [4], [0], [1, 6], [2, 5], [7]],
      [[3, 4], [0, 1, 6], [2, 5], [7]],
      [[3], [4], [0, 1, 6], [2], [5, 7]],
      [[3, 4], [0, 1], [6], [2, 5, 7]],
      [[3, 4], [0], [1, 6], [2, 5, 7]],
      [[3], [4], [0, 1, 6], [2, 5, 7]],
      [[3, 4], [0, 1, 6], [2, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 4, 6, 2, 1, 7, 5] = out1467) = true) ∧
    (decide (fastNext 7 [3, 0, 4, 1, 2, 6, 5, 7] = [[[3], [0, 4], [1, 2], [6], [5], [7]],
      [[3], [0, 4], [1], [2, 6], [5], [7]],
      [[3], [0], [4], [1, 2, 6], [5], [7]],
      [[3], [0], [4], [1, 2, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [3, 4, 1, 0, 6, 2, 5, 7] = out1469) = true) := by decide +kernel

theorem checked1465 : fastSearch 7 9 [4, 3, 6, 1, 0, 7, 5, 2] = out1465 :=
  of_decide_eq_true checkedBatch1465.1

theorem next1466 : fastNext 7 [3, 4, 0, 1, 6, 2, 5, 7] = [[[3, 4], [0, 1], [6], [2], [5], [7]], [[3, 4], [0], [1, 6], [2], [5], [7]], [[3], [4], [0, 1, 6], [2], [5], [7]], [[3, 4], [0], [1], [6], [2, 5], [7]], [[3], [4], [0, 1], [6], [2, 5], [7]], [[3], [4], [0], [1, 6], [2, 5], [7]], [[3, 4], [0, 1, 6], [2, 5], [7]], [[3], [4], [0, 1, 6], [2], [5, 7]], [[3, 4], [0, 1], [6], [2, 5, 7]], [[3, 4], [0], [1, 6], [2, 5, 7]], [[3], [4], [0, 1, 6], [2, 5, 7]], [[3, 4], [0, 1, 6], [2, 5, 7]]] :=
  of_decide_eq_true checkedBatch1465.2.1

theorem checked1467 : fastSearch 7 10 [3, 0, 4, 6, 2, 1, 7, 5] = out1467 :=
  of_decide_eq_true checkedBatch1465.2.2.1

theorem next1468 : fastNext 7 [3, 0, 4, 1, 2, 6, 5, 7] = [[[3], [0, 4], [1, 2], [6], [5], [7]], [[3], [0, 4], [1], [2, 6], [5], [7]], [[3], [0], [4], [1, 2, 6], [5], [7]], [[3], [0], [4], [1, 2, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch1465.2.2.2.1

theorem checked1469 : fastSearch 7 10 [3, 4, 1, 0, 6, 2, 5, 7] = out1469 :=
  of_decide_eq_true checkedBatch1465.2.2.2.2

def out1470 : List Schedule := []

def out1471 : List Schedule := []

def out1472 : List Schedule := []

def out1473 : List Schedule := []

def out1474 : List Schedule := []

private theorem checkedBatch1470 :
    (decide (fastSearch 7 10 [3, 0, 6, 4, 1, 2, 5, 7] = out1470) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 4, 1, 6, 5, 2, 7] = out1471) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 1, 6, 4, 5, 2, 7] = out1472) = true) ∧
    (decide (fastSearch 7 10 [3, 4, 1, 0, 6, 2, 7, 5] = out1473) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 6, 4, 1, 2, 7, 5] = out1474) = true) := by decide +kernel

theorem checked1470 : fastSearch 7 10 [3, 0, 6, 4, 1, 2, 5, 7] = out1470 :=
  of_decide_eq_true checkedBatch1470.1

theorem checked1471 : fastSearch 7 10 [3, 0, 4, 1, 6, 5, 2, 7] = out1471 :=
  of_decide_eq_true checkedBatch1470.2.1

theorem checked1472 : fastSearch 7 10 [3, 0, 1, 6, 4, 5, 2, 7] = out1472 :=
  of_decide_eq_true checkedBatch1470.2.2.1

theorem checked1473 : fastSearch 7 10 [3, 4, 1, 0, 6, 2, 7, 5] = out1473 :=
  of_decide_eq_true checkedBatch1470.2.2.2.1

theorem checked1474 : fastSearch 7 10 [3, 0, 6, 4, 1, 2, 7, 5] = out1474 :=
  of_decide_eq_true checkedBatch1470.2.2.2.2

def out1475 : List Schedule := []

def out1476 : List Schedule := []

def out1477 : List Schedule := []

def out1478 : List Schedule := []

private theorem checkedBatch1475 :
    (decide (fastSearch 7 10 [3, 6, 4, 1, 0, 2, 7, 5] = out1475) = true) ∧
    (decide (fastSearch 7 10 [3, 4, 1, 0, 6, 7, 5, 2] = out1476) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 6, 4, 1, 7, 5, 2] = out1477) = true) ∧
    (decide (fastSearch 7 10 [3, 6, 4, 1, 0, 7, 5, 2] = out1478) = true) ∧
    (decide (fastNext 7 [3, 0, 1, 4, 6, 2, 5, 7] = [[[3], [0, 1, 4], [6], [2], [5], [7]],
      [[3], [0, 1], [4, 6], [2], [5], [7]],
      [[3], [0], [1, 4, 6], [2], [5], [7]],
      [[3], [0, 1], [4], [6], [2, 5], [7]],
      [[3], [0], [1, 4], [6], [2, 5], [7]],
      [[3], [0], [1], [4, 6], [2, 5], [7]],
      [[3], [0, 1, 4], [6], [2], [5, 7]],
      [[3], [0], [1, 4, 6], [2], [5, 7]],
      [[3], [0, 1, 4, 6], [2], [5, 7]],
      [[3], [0, 1, 4], [6], [2, 5, 7]],
      [[3], [0, 1], [4, 6], [2, 5, 7]],
      [[3], [0], [1, 4, 6], [2, 5, 7]],
      [[3], [0, 1, 4, 6], [2, 5, 7]]]) = true) := by decide +kernel

theorem checked1475 : fastSearch 7 10 [3, 6, 4, 1, 0, 2, 7, 5] = out1475 :=
  of_decide_eq_true checkedBatch1475.1

theorem checked1476 : fastSearch 7 10 [3, 4, 1, 0, 6, 7, 5, 2] = out1476 :=
  of_decide_eq_true checkedBatch1475.2.1

theorem checked1477 : fastSearch 7 10 [3, 0, 6, 4, 1, 7, 5, 2] = out1477 :=
  of_decide_eq_true checkedBatch1475.2.2.1

theorem checked1478 : fastSearch 7 10 [3, 6, 4, 1, 0, 7, 5, 2] = out1478 :=
  of_decide_eq_true checkedBatch1475.2.2.2.1

theorem next1479 : fastNext 7 [3, 0, 1, 4, 6, 2, 5, 7] = [[[3], [0, 1, 4], [6], [2], [5], [7]], [[3], [0, 1], [4, 6], [2], [5], [7]], [[3], [0], [1, 4, 6], [2], [5], [7]], [[3], [0, 1], [4], [6], [2, 5], [7]], [[3], [0], [1, 4], [6], [2, 5], [7]], [[3], [0], [1], [4, 6], [2, 5], [7]], [[3], [0, 1, 4], [6], [2], [5, 7]], [[3], [0], [1, 4, 6], [2], [5, 7]], [[3], [0, 1, 4, 6], [2], [5, 7]], [[3], [0, 1, 4], [6], [2, 5, 7]], [[3], [0, 1], [4, 6], [2, 5, 7]], [[3], [0], [1, 4, 6], [2, 5, 7]], [[3], [0, 1, 4, 6], [2, 5, 7]]] :=
  of_decide_eq_true checkedBatch1475.2.2.2.2

end MarkedDeterminantCoverage7
