/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction74
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction74.checked1480
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1480 : List Schedule := []

def out1481 : List Schedule := []

def out1482 : List Schedule := []

def out1483 : List Schedule := []

def out1484 : List Schedule := []

private theorem checkedBatch1480 :
    (decide (fastSearch 7 10 [4, 3, 0, 1, 6, 2, 5, 7] = out1480) = true) ∧
    (decide (fastSearch 7 9 [3, 6, 4, 0, 1, 2, 5, 7] = out1481) = true) ∧
    (decide (fastSearch 7 9 [3, 4, 0, 6, 2, 1, 5, 7] = out1482) = true) ∧
    (decide (fastSearch 7 9 [3, 0, 6, 4, 2, 1, 5, 7] = out1483) = true) ∧
    (decide (fastSearch 7 9 [3, 0, 6, 4, 1, 5, 2, 7] = out1484) = true) := by decide +kernel

theorem checked1480 : fastSearch 7 10 [4, 3, 0, 1, 6, 2, 5, 7] = out1480 :=
  of_decide_eq_true checkedBatch1480.1

theorem checked1481 : fastSearch 7 9 [3, 6, 4, 0, 1, 2, 5, 7] = out1481 :=
  of_decide_eq_true checkedBatch1480.2.1

theorem checked1482 : fastSearch 7 9 [3, 4, 0, 6, 2, 1, 5, 7] = out1482 :=
  of_decide_eq_true checkedBatch1480.2.2.1

theorem checked1483 : fastSearch 7 9 [3, 0, 6, 4, 2, 1, 5, 7] = out1483 :=
  of_decide_eq_true checkedBatch1480.2.2.2.1

theorem checked1484 : fastSearch 7 9 [3, 0, 6, 4, 1, 5, 2, 7] = out1484 :=
  of_decide_eq_true checkedBatch1480.2.2.2.2

def out1485 : List Schedule := []

def out1486 : List Schedule := []

def out1487 : List Schedule := []

def out1488 : List Schedule := []

def out1489 : List Schedule := []

private theorem checkedBatch1485 :
    (decide (fastSearch 7 9 [3, 0, 4, 6, 5, 2, 1, 7] = out1485) = true) ∧
    (decide (fastSearch 7 9 [3, 6, 4, 0, 5, 2, 1, 7] = out1486) = true) ∧
    (decide (fastSearch 7 9 [3, 6, 4, 0, 1, 2, 7, 5] = out1487) = true) ∧
    (decide (fastSearch 7 9 [3, 6, 4, 0, 1, 7, 5, 2] = out1488) = true) ∧
    (decide (fastSearch 7 9 [3, 4, 0, 6, 7, 5, 2, 1] = out1489) = true) := by decide +kernel

theorem checked1485 : fastSearch 7 9 [3, 0, 4, 6, 5, 2, 1, 7] = out1485 :=
  of_decide_eq_true checkedBatch1485.1

theorem checked1486 : fastSearch 7 9 [3, 6, 4, 0, 5, 2, 1, 7] = out1486 :=
  of_decide_eq_true checkedBatch1485.2.1

theorem checked1487 : fastSearch 7 9 [3, 6, 4, 0, 1, 2, 7, 5] = out1487 :=
  of_decide_eq_true checkedBatch1485.2.2.1

theorem checked1488 : fastSearch 7 9 [3, 6, 4, 0, 1, 7, 5, 2] = out1488 :=
  of_decide_eq_true checkedBatch1485.2.2.2.1

theorem checked1489 : fastSearch 7 9 [3, 4, 0, 6, 7, 5, 2, 1] = out1489 :=
  of_decide_eq_true checkedBatch1485.2.2.2.2

def out1490 : List Schedule := []

def out1491 : List Schedule := []

def out1493 : List Schedule := []

def out1494 : List Schedule := []

private theorem checkedBatch1490 :
    (decide (fastSearch 7 9 [3, 0, 6, 4, 7, 5, 2, 1] = out1490) = true) ∧
    (decide (fastSearch 7 9 [3, 6, 4, 0, 7, 5, 2, 1] = out1491) = true) ∧
    (decide (fastNext 7 [3, 0, 4, 6, 1, 2, 5, 7] = [[[3], [0, 4, 6], [1], [2], [5], [7]],
      [[3], [0, 4], [6], [1, 2], [5], [7]],
      [[3], [0], [4, 6], [1, 2], [5], [7]],
      [[3], [0, 4], [6], [1], [2, 5], [7]],
      [[3], [0], [4, 6], [1], [2, 5], [7]],
      [[3], [0], [4], [6], [1, 2, 5], [7]],
      [[3], [0, 4, 6], [1, 2, 5], [7]],
      [[3], [0, 4, 6], [1], [2], [5, 7]],
      [[3], [0, 4, 6], [1], [2, 5, 7]],
      [[3], [0, 4], [6], [1, 2, 5, 7]],
      [[3], [0], [4, 6], [1, 2, 5, 7]],
      [[3], [0, 4, 6], [1, 2, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [0, 4, 3, 6, 1, 2, 5, 7] = out1493) = true) ∧
    (decide (fastSearch 7 10 [0, 4, 3, 1, 6, 5, 2, 7] = out1494) = true) := by decide +kernel

theorem checked1490 : fastSearch 7 9 [3, 0, 6, 4, 7, 5, 2, 1] = out1490 :=
  of_decide_eq_true checkedBatch1490.1

theorem checked1491 : fastSearch 7 9 [3, 6, 4, 0, 7, 5, 2, 1] = out1491 :=
  of_decide_eq_true checkedBatch1490.2.1

theorem next1492 : fastNext 7 [3, 0, 4, 6, 1, 2, 5, 7] = [[[3], [0, 4, 6], [1], [2], [5], [7]], [[3], [0, 4], [6], [1, 2], [5], [7]], [[3], [0], [4, 6], [1, 2], [5], [7]], [[3], [0, 4], [6], [1], [2, 5], [7]], [[3], [0], [4, 6], [1], [2, 5], [7]], [[3], [0], [4], [6], [1, 2, 5], [7]], [[3], [0, 4, 6], [1, 2, 5], [7]], [[3], [0, 4, 6], [1], [2], [5, 7]], [[3], [0, 4, 6], [1], [2, 5, 7]], [[3], [0, 4], [6], [1, 2, 5, 7]], [[3], [0], [4, 6], [1, 2, 5, 7]], [[3], [0, 4, 6], [1, 2, 5, 7]]] :=
  of_decide_eq_true checkedBatch1490.2.2.1

theorem checked1493 : fastSearch 7 10 [0, 4, 3, 6, 1, 2, 5, 7] = out1493 :=
  of_decide_eq_true checkedBatch1490.2.2.2.1

theorem checked1494 : fastSearch 7 10 [0, 4, 3, 1, 6, 5, 2, 7] = out1494 :=
  of_decide_eq_true checkedBatch1490.2.2.2.2

def out1495 : List Schedule := []

def out1496 : List Schedule := []

def out1497 : List Schedule := []

def out1498 : List Schedule := []

def out1499 : List Schedule := []

private theorem checkedBatch1495 :
    (decide (fastSearch 7 9 [4, 3, 0, 6, 1, 5, 2, 7] = out1495) = true) ∧
    (decide (fastSearch 7 9 [0, 6, 4, 3, 1, 5, 2, 7] = out1496) = true) ∧
    (decide (fastSearch 7 9 [3, 0, 4, 6, 5, 1, 2, 7] = out1497) = true) ∧
    (decide (fastSearch 7 9 [0, 4, 3, 6, 5, 1, 2, 7] = out1498) = true) ∧
    (decide (fastSearch 7 9 [0, 3, 6, 4, 5, 1, 2, 7] = out1499) = true) := by decide +kernel

theorem checked1495 : fastSearch 7 9 [4, 3, 0, 6, 1, 5, 2, 7] = out1495 :=
  of_decide_eq_true checkedBatch1495.1

theorem checked1496 : fastSearch 7 9 [0, 6, 4, 3, 1, 5, 2, 7] = out1496 :=
  of_decide_eq_true checkedBatch1495.2.1

theorem checked1497 : fastSearch 7 9 [3, 0, 4, 6, 5, 1, 2, 7] = out1497 :=
  of_decide_eq_true checkedBatch1495.2.2.1

theorem checked1498 : fastSearch 7 9 [0, 4, 3, 6, 5, 1, 2, 7] = out1498 :=
  of_decide_eq_true checkedBatch1495.2.2.2.1

theorem checked1499 : fastSearch 7 9 [0, 3, 6, 4, 5, 1, 2, 7] = out1499 :=
  of_decide_eq_true checkedBatch1495.2.2.2.2

end MarkedDeterminantCoverage7
