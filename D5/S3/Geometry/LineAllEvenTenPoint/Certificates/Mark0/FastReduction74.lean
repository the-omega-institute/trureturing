/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction74
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction74.checked1480
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1480 : List Schedule := []

def out1481 : List Schedule := []

def out1482 : List Schedule := []

def out1483 : List Schedule := []

def out1484 : List Schedule := []

private theorem checkedBatch1480 :
    (decide (fastSearch 0 10 [4, 0, 7, 5, 2, 1, 3, 6] = out1480) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 1, 5, 2, 7, 6, 3] = out1481) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 1, 2, 7, 5, 6, 3] = out1482) = true) ∧
    (decide (fastSearch 0 10 [4, 0, 2, 1, 7, 5, 6, 3] = out1483) = true) ∧
    (decide (fastSearch 0 10 [4, 0, 7, 5, 2, 1, 6, 3] = out1484) = true) := by decide +kernel

theorem checked1480 : fastSearch 0 10 [4, 0, 7, 5, 2, 1, 3, 6] = out1480 :=
  of_decide_eq_true checkedBatch1480.1

theorem checked1481 : fastSearch 0 10 [0, 4, 1, 5, 2, 7, 6, 3] = out1481 :=
  of_decide_eq_true checkedBatch1480.2.1

theorem checked1482 : fastSearch 0 10 [0, 4, 1, 2, 7, 5, 6, 3] = out1482 :=
  of_decide_eq_true checkedBatch1480.2.2.1

theorem checked1483 : fastSearch 0 10 [4, 0, 2, 1, 7, 5, 6, 3] = out1483 :=
  of_decide_eq_true checkedBatch1480.2.2.2.1

theorem checked1484 : fastSearch 0 10 [4, 0, 7, 5, 2, 1, 6, 3] = out1484 :=
  of_decide_eq_true checkedBatch1480.2.2.2.2

def out1486 : List Schedule := []

def out1487 : List Schedule := []

def out1488 : List Schedule := []

def out1489 : List Schedule := []

private theorem checkedBatch1485 :
    (decide (fastNext 0 [0, 4, 1, 2, 5, 7, 3, 6] = [[[0], [4], [1, 2, 5], [7], [3], [6]],
      [[0, 4], [1, 2, 5], [7], [3], [6]],
      [[0], [4], [1, 2], [5, 7], [3], [6]],
      [[0], [4], [1], [2, 5, 7], [3], [6]],
      [[0, 4], [1], [2, 5, 7], [3], [6]],
      [[0, 4], [1, 2, 5, 7], [3], [6]],
      [[0], [4], [1, 2], [5], [7], [3, 6]],
      [[0], [4], [1], [2, 5], [7], [3, 6]],
      [[0], [4], [1], [2], [5, 7], [3, 6]],
      [[0, 4], [1, 2], [5, 7], [3, 6]],
      [[0, 4], [1, 2, 5, 7], [3, 6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 4, 1, 2, 7, 3, 6] = out1486) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 7, 5, 1, 2, 3, 6] = out1487) = true) ∧
    (decide (fastSearch 0 9 [4, 0, 7, 5, 1, 2, 3, 6] = out1488) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 5, 1, 7, 3, 2, 6] = out1489) = true) := by decide +kernel

theorem next1485 : fastNext 0 [0, 4, 1, 2, 5, 7, 3, 6] = [[[0], [4], [1, 2, 5], [7], [3], [6]], [[0, 4], [1, 2, 5], [7], [3], [6]], [[0], [4], [1, 2], [5, 7], [3], [6]], [[0], [4], [1], [2, 5, 7], [3], [6]], [[0, 4], [1], [2, 5, 7], [3], [6]], [[0, 4], [1, 2, 5, 7], [3], [6]], [[0], [4], [1, 2], [5], [7], [3, 6]], [[0], [4], [1], [2, 5], [7], [3, 6]], [[0], [4], [1], [2], [5, 7], [3, 6]], [[0, 4], [1, 2], [5, 7], [3, 6]], [[0, 4], [1, 2, 5, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch1485.1

theorem checked1486 : fastSearch 0 10 [0, 5, 4, 1, 2, 7, 3, 6] = out1486 :=
  of_decide_eq_true checkedBatch1485.2.1

theorem checked1487 : fastSearch 0 9 [0, 4, 7, 5, 1, 2, 3, 6] = out1487 :=
  of_decide_eq_true checkedBatch1485.2.2.1

theorem checked1488 : fastSearch 0 9 [4, 0, 7, 5, 1, 2, 3, 6] = out1488 :=
  of_decide_eq_true checkedBatch1485.2.2.2.1

theorem checked1489 : fastSearch 0 9 [0, 4, 5, 1, 7, 3, 2, 6] = out1489 :=
  of_decide_eq_true checkedBatch1485.2.2.2.2

def out1490 : List Schedule := []

def out1491 : List Schedule := []

def out1492 : List Schedule := []

def out1493 : List Schedule := []

def out1494 : List Schedule := []

private theorem checkedBatch1490 :
    (decide (fastSearch 0 9 [0, 4, 1, 7, 5, 3, 2, 6] = out1490) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 1, 7, 5, 2, 6, 3] = out1491) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 1, 5, 7, 6, 3, 2] = out1492) = true) ∧
    (decide (fastSearch 0 9 [4, 0, 1, 5, 7, 6, 3, 2] = out1493) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 7, 5, 1, 6, 3, 2] = out1494) = true) := by decide +kernel

theorem checked1490 : fastSearch 0 9 [0, 4, 1, 7, 5, 3, 2, 6] = out1490 :=
  of_decide_eq_true checkedBatch1490.1

theorem checked1491 : fastSearch 0 9 [0, 4, 1, 7, 5, 2, 6, 3] = out1491 :=
  of_decide_eq_true checkedBatch1490.2.1

theorem checked1492 : fastSearch 0 9 [0, 4, 1, 5, 7, 6, 3, 2] = out1492 :=
  of_decide_eq_true checkedBatch1490.2.2.1

theorem checked1493 : fastSearch 0 9 [4, 0, 1, 5, 7, 6, 3, 2] = out1493 :=
  of_decide_eq_true checkedBatch1490.2.2.2.1

theorem checked1494 : fastSearch 0 9 [0, 4, 7, 5, 1, 6, 3, 2] = out1494 :=
  of_decide_eq_true checkedBatch1490.2.2.2.2

def out1495 : List Schedule := []

def out1497 : List Schedule := []

def out1498 : List Schedule := []

def out1499 : List Schedule := []

private theorem checkedBatch1495 :
    (decide (fastSearch 0 9 [4, 0, 7, 5, 1, 6, 3, 2] = out1495) = true) ∧
    (decide (fastNext 0 [0, 4, 1, 5, 7, 2, 3, 6] = [[[0], [4], [1, 5, 7], [2], [3], [6]],
      [[0, 4], [1, 5, 7], [2], [3], [6]],
      [[0], [4], [1, 5], [7], [2, 3], [6]],
      [[0], [4], [1], [5, 7], [2, 3], [6]],
      [[0], [4], [1, 5], [7], [2], [3, 6]],
      [[0], [4], [1], [5, 7], [2], [3, 6]],
      [[0], [4], [1], [5], [7], [2, 3, 6]],
      [[0, 4], [1], [5], [7], [2, 3, 6]],
      [[0], [4], [1, 5, 7], [2, 3, 6]],
      [[0, 4], [1, 5, 7], [2, 3, 6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 5, 4, 7, 2, 3, 6] = out1497) = true) ∧
    (decide (fastSearch 0 10 [5, 4, 1, 0, 7, 2, 3, 6] = out1498) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 5, 4, 2, 7, 6, 3] = out1499) = true) := by decide +kernel

theorem checked1495 : fastSearch 0 9 [4, 0, 7, 5, 1, 6, 3, 2] = out1495 :=
  of_decide_eq_true checkedBatch1495.1

theorem next1496 : fastNext 0 [0, 4, 1, 5, 7, 2, 3, 6] = [[[0], [4], [1, 5, 7], [2], [3], [6]], [[0, 4], [1, 5, 7], [2], [3], [6]], [[0], [4], [1, 5], [7], [2, 3], [6]], [[0], [4], [1], [5, 7], [2, 3], [6]], [[0], [4], [1, 5], [7], [2], [3, 6]], [[0], [4], [1], [5, 7], [2], [3, 6]], [[0], [4], [1], [5], [7], [2, 3, 6]], [[0, 4], [1], [5], [7], [2, 3, 6]], [[0], [4], [1, 5, 7], [2, 3, 6]], [[0, 4], [1, 5, 7], [2, 3, 6]]] :=
  of_decide_eq_true checkedBatch1495.2.1

theorem checked1497 : fastSearch 0 10 [0, 1, 5, 4, 7, 2, 3, 6] = out1497 :=
  of_decide_eq_true checkedBatch1495.2.2.1

theorem checked1498 : fastSearch 0 10 [5, 4, 1, 0, 7, 2, 3, 6] = out1498 :=
  of_decide_eq_true checkedBatch1495.2.2.2.1

theorem checked1499 : fastSearch 0 10 [0, 1, 5, 4, 2, 7, 6, 3] = out1499 :=
  of_decide_eq_true checkedBatch1495.2.2.2.2

end MarkedDeterminantCoverage0
