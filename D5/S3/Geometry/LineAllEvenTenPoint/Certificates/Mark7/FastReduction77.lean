/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction77
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction77.checked1540
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1540 : List Schedule := []

def out1541 : List Schedule := []

def out1543 : List Schedule := []

def out1544 : List Schedule := []

private theorem checkedBatch1540 :
    (decide (fastSearch 7 10 [0, 3, 6, 1, 5, 2, 4, 7] = out1540) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 6, 1, 5, 2, 7, 4] = out1541) = true) ∧
    (decide (fastNext 7 [0, 3, 1, 6, 2, 5, 4, 7] = [[[0, 3], [1, 6], [2], [5], [4], [7]],
      [[0, 3], [1], [6], [2, 5], [4], [7]],
      [[0], [3], [1, 6], [2, 5], [4], [7]],
      [[0, 3], [1, 6], [2, 5], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [3, 0, 6, 2, 1, 5, 4, 7] = out1543) = true) ∧
    (decide (fastSearch 7 11 [0, 3, 6, 2, 1, 4, 7, 5] = out1544) = true) := by decide +kernel

theorem checked1540 : fastSearch 7 10 [0, 3, 6, 1, 5, 2, 4, 7] = out1540 :=
  of_decide_eq_true checkedBatch1540.1

theorem checked1541 : fastSearch 7 10 [3, 0, 6, 1, 5, 2, 7, 4] = out1541 :=
  of_decide_eq_true checkedBatch1540.2.1

theorem next1542 : fastNext 7 [0, 3, 1, 6, 2, 5, 4, 7] = [[[0, 3], [1, 6], [2], [5], [4], [7]], [[0, 3], [1], [6], [2, 5], [4], [7]], [[0], [3], [1, 6], [2, 5], [4], [7]], [[0, 3], [1, 6], [2, 5], [4, 7]]] :=
  of_decide_eq_true checkedBatch1540.2.2.1

theorem checked1543 : fastSearch 7 11 [3, 0, 6, 2, 1, 5, 4, 7] = out1543 :=
  of_decide_eq_true checkedBatch1540.2.2.2.1

theorem checked1544 : fastSearch 7 11 [0, 3, 6, 2, 1, 4, 7, 5] = out1544 :=
  of_decide_eq_true checkedBatch1540.2.2.2.2

def out1545 : List Schedule := []

def out1546 : List Schedule := []

def out1547 : List Schedule := []

def out1548 : List Schedule := []

private theorem checkedBatch1545 :
    (decide (fastSearch 7 11 [3, 0, 2, 1, 6, 7, 5, 4] = out1545) = true) ∧
    (decide (fastSearch 7 11 [3, 0, 1, 6, 2, 7, 5, 4] = out1546) = true) ∧
    (decide (fastSearch 7 11 [0, 3, 6, 2, 1, 7, 5, 4] = out1547) = true) ∧
    (decide (fastSearch 7 11 [3, 0, 6, 2, 1, 7, 5, 4] = out1548) = true) ∧
    (decide (fastNext 7 [0, 3, 1, 2, 6, 4, 5, 7] = [[[0, 3], [1, 2], [6], [4], [5], [7]],
      [[0, 3], [1], [2, 6], [4], [5], [7]],
      [[0], [3], [1, 2, 6], [4], [5], [7]],
      [[0, 3], [1], [2], [6], [4, 5], [7]],
      [[0], [3], [1, 2], [6], [4, 5], [7]],
      [[0], [3], [1], [2, 6], [4, 5], [7]],
      [[0, 3], [1, 2, 6], [4, 5], [7]],
      [[0], [3], [1, 2, 6], [4], [5, 7]],
      [[0, 3], [1, 2], [6], [4, 5, 7]],
      [[0, 3], [1], [2, 6], [4, 5, 7]],
      [[0], [3], [1, 2, 6], [4, 5, 7]],
      [[0, 3], [1, 2, 6], [4, 5, 7]]]) = true) := by decide +kernel

theorem checked1545 : fastSearch 7 11 [3, 0, 2, 1, 6, 7, 5, 4] = out1545 :=
  of_decide_eq_true checkedBatch1545.1

theorem checked1546 : fastSearch 7 11 [3, 0, 1, 6, 2, 7, 5, 4] = out1546 :=
  of_decide_eq_true checkedBatch1545.2.1

theorem checked1547 : fastSearch 7 11 [0, 3, 6, 2, 1, 7, 5, 4] = out1547 :=
  of_decide_eq_true checkedBatch1545.2.2.1

theorem checked1548 : fastSearch 7 11 [3, 0, 6, 2, 1, 7, 5, 4] = out1548 :=
  of_decide_eq_true checkedBatch1545.2.2.2.1

theorem next1549 : fastNext 7 [0, 3, 1, 2, 6, 4, 5, 7] = [[[0, 3], [1, 2], [6], [4], [5], [7]], [[0, 3], [1], [2, 6], [4], [5], [7]], [[0], [3], [1, 2, 6], [4], [5], [7]], [[0, 3], [1], [2], [6], [4, 5], [7]], [[0], [3], [1, 2], [6], [4, 5], [7]], [[0], [3], [1], [2, 6], [4, 5], [7]], [[0, 3], [1, 2, 6], [4, 5], [7]], [[0], [3], [1, 2, 6], [4], [5, 7]], [[0, 3], [1, 2], [6], [4, 5, 7]], [[0, 3], [1], [2, 6], [4, 5, 7]], [[0], [3], [1, 2, 6], [4, 5, 7]], [[0, 3], [1, 2, 6], [4, 5, 7]]] :=
  of_decide_eq_true checkedBatch1545.2.2.2.2

def out1550 : List Schedule := []

def out1551 : List Schedule := []

def out1552 : List Schedule := []

def out1553 : List Schedule := []

def out1554 : List Schedule := []

private theorem checkedBatch1550 :
    (decide (fastSearch 7 11 [3, 1, 0, 6, 4, 2, 5, 7] = out1550) = true) ∧
    (decide (fastSearch 7 11 [1, 0, 6, 3, 4, 2, 5, 7] = out1551) = true) ∧
    (decide (fastSearch 7 11 [0, 6, 3, 1, 4, 2, 5, 7] = out1552) = true) ∧
    (decide (fastSearch 7 11 [1, 0, 3, 6, 4, 5, 2, 7] = out1553) = true) ∧
    (decide (fastSearch 7 11 [0, 3, 1, 6, 4, 5, 2, 7] = out1554) = true) := by decide +kernel

theorem checked1550 : fastSearch 7 11 [3, 1, 0, 6, 4, 2, 5, 7] = out1550 :=
  of_decide_eq_true checkedBatch1550.1

theorem checked1551 : fastSearch 7 11 [1, 0, 6, 3, 4, 2, 5, 7] = out1551 :=
  of_decide_eq_true checkedBatch1550.2.1

theorem checked1552 : fastSearch 7 11 [0, 6, 3, 1, 4, 2, 5, 7] = out1552 :=
  of_decide_eq_true checkedBatch1550.2.2.1

theorem checked1553 : fastSearch 7 11 [1, 0, 3, 6, 4, 5, 2, 7] = out1553 :=
  of_decide_eq_true checkedBatch1550.2.2.2.1

theorem checked1554 : fastSearch 7 11 [0, 3, 1, 6, 4, 5, 2, 7] = out1554 :=
  of_decide_eq_true checkedBatch1550.2.2.2.2

def out1555 : List Schedule := []

def out1556 : List Schedule := []

def out1557 : List Schedule := []

def out1558 : List Schedule := []

def out1559 : List Schedule := []

private theorem checkedBatch1555 :
    (decide (fastSearch 7 11 [0, 1, 6, 3, 4, 5, 2, 7] = out1555) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 0, 6, 4, 2, 7, 5] = out1556) = true) ∧
    (decide (fastSearch 7 11 [0, 6, 3, 1, 4, 2, 7, 5] = out1557) = true) ∧
    (decide (fastSearch 7 11 [6, 3, 1, 0, 4, 2, 7, 5] = out1558) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 0, 6, 4, 7, 5, 2] = out1559) = true) := by decide +kernel

theorem checked1555 : fastSearch 7 11 [0, 1, 6, 3, 4, 5, 2, 7] = out1555 :=
  of_decide_eq_true checkedBatch1555.1

theorem checked1556 : fastSearch 7 11 [3, 1, 0, 6, 4, 2, 7, 5] = out1556 :=
  of_decide_eq_true checkedBatch1555.2.1

theorem checked1557 : fastSearch 7 11 [0, 6, 3, 1, 4, 2, 7, 5] = out1557 :=
  of_decide_eq_true checkedBatch1555.2.2.1

theorem checked1558 : fastSearch 7 11 [6, 3, 1, 0, 4, 2, 7, 5] = out1558 :=
  of_decide_eq_true checkedBatch1555.2.2.2.1

theorem checked1559 : fastSearch 7 11 [3, 1, 0, 6, 4, 7, 5, 2] = out1559 :=
  of_decide_eq_true checkedBatch1555.2.2.2.2

end MarkedDeterminantCoverage7
