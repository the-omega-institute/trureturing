/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction72
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction72.checked1440
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1440 : List Schedule := []

def out1441 : List Schedule := []

def out1443 : List Schedule := []

def out1444 : List Schedule := []

private theorem checkedBatch1440 :
    (decide (fastSearch 7 10 [2, 0, 6, 4, 1, 5, 3, 7] = out1440) = true) ∧
    (decide (fastSearch 7 10 [2, 6, 0, 4, 1, 7, 5, 3] = out1441) = true) ∧
    (decide (fastNext 7 [2, 0, 6, 1, 4, 3, 5, 7] = [[[2], [0, 6], [1, 4], [3], [5], [7]],
      [[2], [0, 6], [1], [4], [3, 5], [7]],
      [[2], [0], [6], [1, 4], [3, 5], [7]],
      [[2], [0, 6], [1, 4], [3, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [0, 2, 6, 1, 4, 5, 3, 7] = out1443) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 6, 1, 4, 7, 5, 3] = out1444) = true) := by decide +kernel

theorem checked1440 : fastSearch 7 10 [2, 0, 6, 4, 1, 5, 3, 7] = out1440 :=
  of_decide_eq_true checkedBatch1440.1

theorem checked1441 : fastSearch 7 10 [2, 6, 0, 4, 1, 7, 5, 3] = out1441 :=
  of_decide_eq_true checkedBatch1440.2.1

theorem next1442 : fastNext 7 [2, 0, 6, 1, 4, 3, 5, 7] = [[[2], [0, 6], [1, 4], [3], [5], [7]], [[2], [0, 6], [1], [4], [3, 5], [7]], [[2], [0], [6], [1, 4], [3, 5], [7]], [[2], [0, 6], [1, 4], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch1440.2.2.1

theorem checked1443 : fastSearch 7 11 [0, 2, 6, 1, 4, 5, 3, 7] = out1443 :=
  of_decide_eq_true checkedBatch1440.2.2.2.1

theorem checked1444 : fastSearch 7 11 [2, 0, 6, 1, 4, 7, 5, 3] = out1444 :=
  of_decide_eq_true checkedBatch1440.2.2.2.2

def out1446 : List Schedule := []

def out1447 : List Schedule := []

def out1448 : List Schedule := []

def out1449 : List Schedule := []

private theorem checkedBatch1445 :
    (decide (fastNext 7 [0, 2, 1, 6, 4, 3, 5, 7] = [[[0, 2], [1, 6], [4], [3], [5], [7]],
      [[0, 2], [1], [6], [4], [3, 5], [7]],
      [[0], [2], [1, 6], [4], [3, 5], [7]],
      [[0, 2], [1, 6], [4], [3, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 12 [0, 2, 4, 3, 1, 6, 7, 5] = out1446) = true) ∧
    (decide (fastSearch 7 12 [2, 0, 3, 1, 6, 4, 7, 5] = out1447) = true) ∧
    (decide (fastSearch 7 12 [0, 2, 1, 6, 4, 3, 7, 5] = out1448) = true) ∧
    (decide (fastSearch 7 12 [0, 2, 6, 4, 3, 1, 7, 5] = out1449) = true) := by decide +kernel

theorem next1445 : fastNext 7 [0, 2, 1, 6, 4, 3, 5, 7] = [[[0, 2], [1, 6], [4], [3], [5], [7]], [[0, 2], [1], [6], [4], [3, 5], [7]], [[0], [2], [1, 6], [4], [3, 5], [7]], [[0, 2], [1, 6], [4], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch1445.1

theorem checked1446 : fastSearch 7 12 [0, 2, 4, 3, 1, 6, 7, 5] = out1446 :=
  of_decide_eq_true checkedBatch1445.2.1

theorem checked1447 : fastSearch 7 12 [2, 0, 3, 1, 6, 4, 7, 5] = out1447 :=
  of_decide_eq_true checkedBatch1445.2.2.1

theorem checked1448 : fastSearch 7 12 [0, 2, 1, 6, 4, 3, 7, 5] = out1448 :=
  of_decide_eq_true checkedBatch1445.2.2.2.1

theorem checked1449 : fastSearch 7 12 [0, 2, 6, 4, 3, 1, 7, 5] = out1449 :=
  of_decide_eq_true checkedBatch1445.2.2.2.2

def out1450 : List Schedule := []

def out1452 : List Schedule := []

def out1453 : List Schedule := []

def out1454 : List Schedule := []

private theorem checkedBatch1450 :
    (decide (fastSearch 7 12 [2, 0, 6, 4, 3, 1, 7, 5] = out1450) = true) ∧
    (decide (fastNext 7 [0, 2, 1, 3, 4, 6, 5, 7] = [[[0, 2], [1, 3], [4], [6], [5], [7]],
      [[0, 2], [1], [3, 4], [6], [5], [7]],
      [[0], [2], [1, 3, 4], [6], [5], [7]],
      [[0, 2], [1], [3], [4, 6], [5], [7]],
      [[0], [2], [1, 3], [4, 6], [5], [7]],
      [[0], [2], [1], [3, 4, 6], [5], [7]],
      [[0], [2], [1, 3, 4], [6], [5, 7]],
      [[0, 2], [1, 3], [4, 6], [5, 7]],
      [[0], [2], [1], [3, 4, 6], [5, 7]],
      [[0], [2], [1, 3, 4, 6], [5, 7]],
      [[0, 2], [1, 3, 4, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 12 [3, 1, 0, 2, 4, 6, 5, 7] = out1452) = true) ∧
    (decide (fastSearch 7 10 [3, 4, 0, 2, 1, 6, 5, 7] = out1453) = true) ∧
    (decide (fastSearch 7 9 [4, 3, 1, 0, 6, 2, 5, 7] = out1454) = true) := by decide +kernel

theorem checked1450 : fastSearch 7 12 [2, 0, 6, 4, 3, 1, 7, 5] = out1450 :=
  of_decide_eq_true checkedBatch1450.1

theorem next1451 : fastNext 7 [0, 2, 1, 3, 4, 6, 5, 7] = [[[0, 2], [1, 3], [4], [6], [5], [7]], [[0, 2], [1], [3, 4], [6], [5], [7]], [[0], [2], [1, 3, 4], [6], [5], [7]], [[0, 2], [1], [3], [4, 6], [5], [7]], [[0], [2], [1, 3], [4, 6], [5], [7]], [[0], [2], [1], [3, 4, 6], [5], [7]], [[0], [2], [1, 3, 4], [6], [5, 7]], [[0, 2], [1, 3], [4, 6], [5, 7]], [[0], [2], [1], [3, 4, 6], [5, 7]], [[0], [2], [1, 3, 4, 6], [5, 7]], [[0, 2], [1, 3, 4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch1450.2.1

theorem checked1452 : fastSearch 7 12 [3, 1, 0, 2, 4, 6, 5, 7] = out1452 :=
  of_decide_eq_true checkedBatch1450.2.2.1

theorem checked1453 : fastSearch 7 10 [3, 4, 0, 2, 1, 6, 5, 7] = out1453 :=
  of_decide_eq_true checkedBatch1450.2.2.2.1

theorem checked1454 : fastSearch 7 9 [4, 3, 1, 0, 6, 2, 5, 7] = out1454 :=
  of_decide_eq_true checkedBatch1450.2.2.2.2

def out1455 : List Schedule := []

def out1456 : List Schedule := []

def out1457 : List Schedule := []

def out1458 : List Schedule := []

def out1459 : List Schedule := []

private theorem checkedBatch1455 :
    (decide (fastSearch 7 9 [4, 3, 0, 6, 1, 2, 5, 7] = out1455) = true) ∧
    (decide (fastSearch 7 9 [3, 4, 6, 1, 0, 2, 5, 7] = out1456) = true) ∧
    (decide (fastSearch 7 9 [4, 3, 0, 1, 6, 5, 2, 7] = out1457) = true) ∧
    (decide (fastSearch 7 9 [3, 4, 1, 0, 6, 5, 2, 7] = out1458) = true) ∧
    (decide (fastSearch 7 9 [3, 4, 0, 6, 1, 5, 2, 7] = out1459) = true) := by decide +kernel

theorem checked1455 : fastSearch 7 9 [4, 3, 0, 6, 1, 2, 5, 7] = out1455 :=
  of_decide_eq_true checkedBatch1455.1

theorem checked1456 : fastSearch 7 9 [3, 4, 6, 1, 0, 2, 5, 7] = out1456 :=
  of_decide_eq_true checkedBatch1455.2.1

theorem checked1457 : fastSearch 7 9 [4, 3, 0, 1, 6, 5, 2, 7] = out1457 :=
  of_decide_eq_true checkedBatch1455.2.2.1

theorem checked1458 : fastSearch 7 9 [3, 4, 1, 0, 6, 5, 2, 7] = out1458 :=
  of_decide_eq_true checkedBatch1455.2.2.2.1

theorem checked1459 : fastSearch 7 9 [3, 4, 0, 6, 1, 5, 2, 7] = out1459 :=
  of_decide_eq_true checkedBatch1455.2.2.2.2

end MarkedDeterminantCoverage7
