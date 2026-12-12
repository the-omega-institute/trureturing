/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction72
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction72.checked1440
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1440 : List Schedule := []

def out1441 : List Schedule := []

def out1442 : List Schedule := []

def out1444 : List Schedule := []

private theorem checkedBatch1440 :
    (decide (fastSearch 0 11 [1, 0, 4, 3, 7, 2, 6, 5] = out1440) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 3, 1, 7, 2, 6, 5] = out1441) = true) ∧
    (decide (fastSearch 0 11 [4, 3, 1, 0, 7, 2, 6, 5] = out1442) = true) ∧
    (decide (fastNext 0 [0, 1, 3, 4, 2, 7, 5, 6] = [[[0], [1, 3, 4], [2], [7], [5], [6]],
      [[0], [1, 3], [4], [2, 7], [5], [6]],
      [[0], [1], [3, 4], [2, 7], [5], [6]],
      [[0, 1, 3, 4], [2, 7], [5], [6]],
      [[0], [1, 3], [4], [2], [7], [5, 6]],
      [[0], [1], [3, 4], [2], [7], [5, 6]],
      [[0, 1, 3, 4], [2], [7], [5, 6]],
      [[0], [1], [3], [4], [2, 7], [5, 6]],
      [[0, 1, 3], [4], [2, 7], [5, 6]],
      [[0, 1], [3, 4], [2, 7], [5, 6]],
      [[0], [1, 3, 4], [2, 7], [5, 6]],
      [[0, 1, 3, 4], [2, 7], [5, 6]]]) = true) ∧
    (decide (fastSearch 0 12 [3, 1, 0, 4, 2, 7, 5, 6] = out1444) = true) := by decide +kernel

theorem checked1440 : fastSearch 0 11 [1, 0, 4, 3, 7, 2, 6, 5] = out1440 :=
  of_decide_eq_true checkedBatch1440.1

theorem checked1441 : fastSearch 0 11 [0, 4, 3, 1, 7, 2, 6, 5] = out1441 :=
  of_decide_eq_true checkedBatch1440.2.1

theorem checked1442 : fastSearch 0 11 [4, 3, 1, 0, 7, 2, 6, 5] = out1442 :=
  of_decide_eq_true checkedBatch1440.2.2.1

theorem next1443 : fastNext 0 [0, 1, 3, 4, 2, 7, 5, 6] = [[[0], [1, 3, 4], [2], [7], [5], [6]], [[0], [1, 3], [4], [2, 7], [5], [6]], [[0], [1], [3, 4], [2, 7], [5], [6]], [[0, 1, 3, 4], [2, 7], [5], [6]], [[0], [1, 3], [4], [2], [7], [5, 6]], [[0], [1], [3, 4], [2], [7], [5, 6]], [[0, 1, 3, 4], [2], [7], [5, 6]], [[0], [1], [3], [4], [2, 7], [5, 6]], [[0, 1, 3], [4], [2, 7], [5, 6]], [[0, 1], [3, 4], [2, 7], [5, 6]], [[0], [1, 3, 4], [2, 7], [5, 6]], [[0, 1, 3, 4], [2, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch1440.2.2.2.1

theorem checked1444 : fastSearch 0 12 [3, 1, 0, 4, 2, 7, 5, 6] = out1444 :=
  of_decide_eq_true checkedBatch1440.2.2.2.2

def out1445 : List Schedule := []

def out1446 : List Schedule := []

def out1447 : List Schedule := []

def out1448 : List Schedule := []

private theorem checkedBatch1445 :
    (decide (fastSearch 0 10 [0, 3, 7, 1, 5, 2, 4, 6] = out1445) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 7, 1, 2, 5, 6, 4] = out1446) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 1, 7, 5, 2, 6, 4] = out1447) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 7, 1, 5, 2, 6, 4] = out1448) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 7, 2, 5, 4, 6] = [[[0], [3], [1, 7], [2, 5], [4], [6]],
      [[0], [3], [1, 7], [2], [5], [4, 6]],
      [[0], [3], [1], [7], [2, 5], [4, 6]],
      [[0, 3], [1, 7], [2, 5], [4, 6]]]) = true) := by decide +kernel

theorem checked1445 : fastSearch 0 10 [0, 3, 7, 1, 5, 2, 4, 6] = out1445 :=
  of_decide_eq_true checkedBatch1445.1

theorem checked1446 : fastSearch 0 10 [0, 3, 7, 1, 2, 5, 6, 4] = out1446 :=
  of_decide_eq_true checkedBatch1445.2.1

theorem checked1447 : fastSearch 0 10 [0, 3, 1, 7, 5, 2, 6, 4] = out1447 :=
  of_decide_eq_true checkedBatch1445.2.2.1

theorem checked1448 : fastSearch 0 10 [3, 0, 7, 1, 5, 2, 6, 4] = out1448 :=
  of_decide_eq_true checkedBatch1445.2.2.2.1

theorem next1449 : fastNext 0 [0, 3, 1, 7, 2, 5, 4, 6] = [[[0], [3], [1, 7], [2, 5], [4], [6]], [[0], [3], [1, 7], [2], [5], [4, 6]], [[0], [3], [1], [7], [2, 5], [4, 6]], [[0, 3], [1, 7], [2, 5], [4, 6]]] :=
  of_decide_eq_true checkedBatch1445.2.2.2.2

def out1450 : List Schedule := []

def out1451 : List Schedule := []

def out1453 : List Schedule := []

def out1454 : List Schedule := []

private theorem checkedBatch1450 :
    (decide (fastSearch 0 11 [0, 1, 3, 7, 2, 5, 6, 4] = out1450) = true) ∧
    (decide (fastSearch 0 11 [3, 1, 0, 7, 2, 5, 6, 4] = out1451) = true) ∧
    (decide (fastNext 0 [0, 1, 3, 2, 7, 5, 4, 6] = [[[0], [1, 3], [2, 7], [5], [4], [6]],
      [[0], [1, 3], [2], [7], [5], [4, 6]],
      [[0], [1], [3], [2, 7], [5], [4, 6]],
      [[0, 1, 3], [2, 7], [5], [4, 6]]]) = true) ∧
    (decide (fastSearch 0 12 [1, 0, 3, 2, 7, 5, 4, 6] = out1453) = true) ∧
    (decide (fastSearch 0 12 [3, 1, 0, 2, 7, 5, 4, 6] = out1454) = true) := by decide +kernel

theorem checked1450 : fastSearch 0 11 [0, 1, 3, 7, 2, 5, 6, 4] = out1450 :=
  of_decide_eq_true checkedBatch1450.1

theorem checked1451 : fastSearch 0 11 [3, 1, 0, 7, 2, 5, 6, 4] = out1451 :=
  of_decide_eq_true checkedBatch1450.2.1

theorem next1452 : fastNext 0 [0, 1, 3, 2, 7, 5, 4, 6] = [[[0], [1, 3], [2, 7], [5], [4], [6]], [[0], [1, 3], [2], [7], [5], [4, 6]], [[0], [1], [3], [2, 7], [5], [4, 6]], [[0, 1, 3], [2, 7], [5], [4, 6]]] :=
  of_decide_eq_true checkedBatch1450.2.2.1

theorem checked1453 : fastSearch 0 12 [1, 0, 3, 2, 7, 5, 4, 6] = out1453 :=
  of_decide_eq_true checkedBatch1450.2.2.2.1

theorem checked1454 : fastSearch 0 12 [3, 1, 0, 2, 7, 5, 4, 6] = out1454 :=
  of_decide_eq_true checkedBatch1450.2.2.2.2

def out1455 : List Schedule := []

def out1456 : List Schedule := []

def out1458 : List Schedule := []

def out1459 : List Schedule := []

private theorem checkedBatch1455 :
    (decide (fastSearch 0 12 [1, 0, 3, 7, 5, 4, 2, 6] = out1455) = true) ∧
    (decide (fastSearch 0 12 [3, 1, 0, 7, 5, 4, 2, 6] = out1456) = true) ∧
    (decide (fastNext 0 [0, 1, 3, 2, 4, 5, 7, 6] = [[[0], [1, 3], [2, 4], [5], [7], [6]],
      [[0], [1, 3], [2], [4, 5], [7], [6]],
      [[0], [1], [3], [2, 4, 5], [7], [6]],
      [[0, 1], [3], [2, 4, 5], [7], [6]],
      [[0, 1, 3], [2, 4, 5], [7], [6]],
      [[0], [1, 3], [2], [4], [5, 7], [6]],
      [[0], [1], [3], [2, 4], [5, 7], [6]],
      [[0, 1, 3], [2, 4], [5, 7], [6]],
      [[0], [1], [3], [2], [4, 5, 7], [6]],
      [[0, 1], [3], [2], [4, 5, 7], [6]],
      [[0, 1, 3], [2], [4, 5, 7], [6]],
      [[0, 1], [3], [2, 4, 5, 7], [6]],
      [[0, 1, 3], [2, 4, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 13 [3, 2, 1, 0, 4, 5, 7, 6] = out1458) = true) ∧
    (decide (fastSearch 0 12 [0, 4, 2, 1, 3, 5, 7, 6] = out1459) = true) := by decide +kernel

theorem checked1455 : fastSearch 0 12 [1, 0, 3, 7, 5, 4, 2, 6] = out1455 :=
  of_decide_eq_true checkedBatch1455.1

theorem checked1456 : fastSearch 0 12 [3, 1, 0, 7, 5, 4, 2, 6] = out1456 :=
  of_decide_eq_true checkedBatch1455.2.1

theorem next1457 : fastNext 0 [0, 1, 3, 2, 4, 5, 7, 6] = [[[0], [1, 3], [2, 4], [5], [7], [6]], [[0], [1, 3], [2], [4, 5], [7], [6]], [[0], [1], [3], [2, 4, 5], [7], [6]], [[0, 1], [3], [2, 4, 5], [7], [6]], [[0, 1, 3], [2, 4, 5], [7], [6]], [[0], [1, 3], [2], [4], [5, 7], [6]], [[0], [1], [3], [2, 4], [5, 7], [6]], [[0, 1, 3], [2, 4], [5, 7], [6]], [[0], [1], [3], [2], [4, 5, 7], [6]], [[0, 1], [3], [2], [4, 5, 7], [6]], [[0, 1, 3], [2], [4, 5, 7], [6]], [[0, 1], [3], [2, 4, 5, 7], [6]], [[0, 1, 3], [2, 4, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch1455.2.2.1

theorem checked1458 : fastSearch 0 13 [3, 2, 1, 0, 4, 5, 7, 6] = out1458 :=
  of_decide_eq_true checkedBatch1455.2.2.2.1

theorem checked1459 : fastSearch 0 12 [0, 4, 2, 1, 3, 5, 7, 6] = out1459 :=
  of_decide_eq_true checkedBatch1455.2.2.2.2

end MarkedDeterminantCoverage0
