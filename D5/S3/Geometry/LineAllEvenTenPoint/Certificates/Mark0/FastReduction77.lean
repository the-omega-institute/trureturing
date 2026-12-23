/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction77
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction77.checked1540
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1540 : List Schedule := []

def out1541 : List Schedule := []

def out1542 : List Schedule := []

def out1543 : List Schedule := []

private theorem checkedBatch1540 :
    (decide (fastSearch 0 10 [0, 1, 4, 7, 3, 6, 5, 2] = out1540) = true) ∧
    (decide (fastSearch 0 10 [1, 0, 4, 7, 3, 6, 5, 2] = out1541) = true) ∧
    (decide (fastSearch 0 10 [0, 7, 4, 1, 3, 6, 5, 2] = out1542) = true) ∧
    (decide (fastSearch 0 10 [7, 4, 1, 0, 3, 6, 5, 2] = out1543) = true) ∧
    (decide (fastNext 0 [0, 1, 4, 7, 3, 2, 5, 6] = [[[0], [1, 4, 7], [3], [2], [5], [6]],
      [[0], [1, 4], [7], [3], [2, 5], [6]],
      [[0], [1], [4, 7], [3], [2, 5], [6]],
      [[0, 1, 4, 7], [3], [2, 5], [6]],
      [[0], [1, 4], [7], [3], [2], [5, 6]],
      [[0], [1], [4, 7], [3], [2], [5, 6]],
      [[0, 1, 4, 7], [3], [2], [5, 6]],
      [[0], [1], [4], [7], [3], [2, 5, 6]],
      [[0, 1], [4], [7], [3], [2, 5, 6]],
      [[0, 1, 4], [7], [3], [2, 5, 6]],
      [[0], [1, 4, 7], [3], [2, 5, 6]],
      [[0, 1, 4, 7], [3], [2, 5, 6]]]) = true) := by decide +kernel

theorem checked1540 : fastSearch 0 10 [0, 1, 4, 7, 3, 6, 5, 2] = out1540 :=
  of_decide_eq_true checkedBatch1540.1

theorem checked1541 : fastSearch 0 10 [1, 0, 4, 7, 3, 6, 5, 2] = out1541 :=
  of_decide_eq_true checkedBatch1540.2.1

theorem checked1542 : fastSearch 0 10 [0, 7, 4, 1, 3, 6, 5, 2] = out1542 :=
  of_decide_eq_true checkedBatch1540.2.2.1

theorem checked1543 : fastSearch 0 10 [7, 4, 1, 0, 3, 6, 5, 2] = out1543 :=
  of_decide_eq_true checkedBatch1540.2.2.2.1

theorem next1544 : fastNext 0 [0, 1, 4, 7, 3, 2, 5, 6] = [[[0], [1, 4, 7], [3], [2], [5], [6]], [[0], [1, 4], [7], [3], [2, 5], [6]], [[0], [1], [4, 7], [3], [2, 5], [6]], [[0, 1, 4, 7], [3], [2, 5], [6]], [[0], [1, 4], [7], [3], [2], [5, 6]], [[0], [1], [4, 7], [3], [2], [5, 6]], [[0, 1, 4, 7], [3], [2], [5, 6]], [[0], [1], [4], [7], [3], [2, 5, 6]], [[0, 1], [4], [7], [3], [2, 5, 6]], [[0, 1, 4], [7], [3], [2, 5, 6]], [[0], [1, 4, 7], [3], [2, 5, 6]], [[0, 1, 4, 7], [3], [2, 5, 6]]] :=
  of_decide_eq_true checkedBatch1540.2.2.2.2

def out1545 : List Schedule := []

def out1546 : List Schedule := []

def out1547 : List Schedule := []

def out1548 : List Schedule := []

def out1549 : List Schedule := []

private theorem checkedBatch1545 :
    (decide (fastSearch 0 11 [1, 0, 4, 7, 3, 2, 5, 6] = out1545) = true) ∧
    (decide (fastSearch 0 11 [4, 1, 0, 7, 3, 2, 5, 6] = out1546) = true) ∧
    (decide (fastSearch 0 9 [0, 7, 4, 1, 2, 6, 3, 5] = out1547) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 1, 7, 6, 2, 3, 5] = out1548) = true) ∧
    (decide (fastSearch 0 9 [0, 1, 7, 4, 6, 2, 3, 5] = out1549) = true) := by decide +kernel

theorem checked1545 : fastSearch 0 11 [1, 0, 4, 7, 3, 2, 5, 6] = out1545 :=
  of_decide_eq_true checkedBatch1545.1

theorem checked1546 : fastSearch 0 11 [4, 1, 0, 7, 3, 2, 5, 6] = out1546 :=
  of_decide_eq_true checkedBatch1545.2.1

theorem checked1547 : fastSearch 0 9 [0, 7, 4, 1, 2, 6, 3, 5] = out1547 :=
  of_decide_eq_true checkedBatch1545.2.2.1

theorem checked1548 : fastSearch 0 9 [0, 4, 1, 7, 6, 2, 3, 5] = out1548 :=
  of_decide_eq_true checkedBatch1545.2.2.2.1

theorem checked1549 : fastSearch 0 9 [0, 1, 7, 4, 6, 2, 3, 5] = out1549 :=
  of_decide_eq_true checkedBatch1545.2.2.2.2

def out1550 : List Schedule := []

def out1551 : List Schedule := []

def out1552 : List Schedule := []

def out1553 : List Schedule := []

def out1554 : List Schedule := []

private theorem checkedBatch1550 :
    (decide (fastSearch 0 9 [7, 4, 1, 0, 6, 2, 3, 5] = out1550) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 1, 7, 2, 6, 5, 3] = out1551) = true) ∧
    (decide (fastSearch 0 9 [0, 1, 7, 4, 2, 6, 5, 3] = out1552) = true) ∧
    (decide (fastSearch 0 9 [7, 4, 1, 0, 2, 6, 5, 3] = out1553) = true) ∧
    (decide (fastSearch 0 9 [0, 1, 4, 7, 6, 2, 5, 3] = out1554) = true) := by decide +kernel

theorem checked1550 : fastSearch 0 9 [7, 4, 1, 0, 6, 2, 3, 5] = out1550 :=
  of_decide_eq_true checkedBatch1550.1

theorem checked1551 : fastSearch 0 9 [0, 4, 1, 7, 2, 6, 5, 3] = out1551 :=
  of_decide_eq_true checkedBatch1550.2.1

theorem checked1552 : fastSearch 0 9 [0, 1, 7, 4, 2, 6, 5, 3] = out1552 :=
  of_decide_eq_true checkedBatch1550.2.2.1

theorem checked1553 : fastSearch 0 9 [7, 4, 1, 0, 2, 6, 5, 3] = out1553 :=
  of_decide_eq_true checkedBatch1550.2.2.2.1

theorem checked1554 : fastSearch 0 9 [0, 1, 4, 7, 6, 2, 5, 3] = out1554 :=
  of_decide_eq_true checkedBatch1550.2.2.2.2

def out1555 : List Schedule := []

def out1556 : List Schedule := []

def out1557 : List Schedule := []

def out1558 : List Schedule := []

private theorem checkedBatch1555 :
    (decide (fastSearch 0 9 [4, 1, 0, 7, 6, 2, 5, 3] = out1555) = true) ∧
    (decide (fastSearch 0 9 [1, 0, 7, 4, 6, 2, 5, 3] = out1556) = true) ∧
    (decide (fastSearch 0 9 [0, 7, 4, 1, 6, 2, 5, 3] = out1557) = true) ∧
    (decide (fastSearch 0 9 [7, 4, 1, 0, 6, 2, 5, 3] = out1558) = true) ∧
    (decide (fastNext 0 [0, 1, 4, 7, 2, 6, 3, 5] = [[[0], [1, 4, 7], [2], [6], [3], [5]],
      [[0], [1, 4], [7], [2, 6], [3], [5]],
      [[0], [1], [4, 7], [2, 6], [3], [5]],
      [[0, 1, 4, 7], [2, 6], [3], [5]],
      [[0], [1, 4], [7], [2], [6], [3, 5]],
      [[0], [1], [4, 7], [2], [6], [3, 5]],
      [[0, 1, 4, 7], [2], [6], [3, 5]],
      [[0], [1], [4], [7], [2, 6], [3, 5]],
      [[0, 1, 4], [7], [2, 6], [3, 5]],
      [[0, 1], [4, 7], [2, 6], [3, 5]],
      [[0], [1, 4, 7], [2, 6], [3, 5]],
      [[0, 1, 4, 7], [2, 6], [3, 5]]]) = true) := by decide +kernel

theorem checked1555 : fastSearch 0 9 [4, 1, 0, 7, 6, 2, 5, 3] = out1555 :=
  of_decide_eq_true checkedBatch1555.1

theorem checked1556 : fastSearch 0 9 [1, 0, 7, 4, 6, 2, 5, 3] = out1556 :=
  of_decide_eq_true checkedBatch1555.2.1

theorem checked1557 : fastSearch 0 9 [0, 7, 4, 1, 6, 2, 5, 3] = out1557 :=
  of_decide_eq_true checkedBatch1555.2.2.1

theorem checked1558 : fastSearch 0 9 [7, 4, 1, 0, 6, 2, 5, 3] = out1558 :=
  of_decide_eq_true checkedBatch1555.2.2.2.1

theorem next1559 : fastNext 0 [0, 1, 4, 7, 2, 6, 3, 5] = [[[0], [1, 4, 7], [2], [6], [3], [5]], [[0], [1, 4], [7], [2, 6], [3], [5]], [[0], [1], [4, 7], [2, 6], [3], [5]], [[0, 1, 4, 7], [2, 6], [3], [5]], [[0], [1, 4], [7], [2], [6], [3, 5]], [[0], [1], [4, 7], [2], [6], [3, 5]], [[0, 1, 4, 7], [2], [6], [3, 5]], [[0], [1], [4], [7], [2, 6], [3, 5]], [[0, 1, 4], [7], [2, 6], [3, 5]], [[0, 1], [4, 7], [2, 6], [3, 5]], [[0], [1, 4, 7], [2, 6], [3, 5]], [[0, 1, 4, 7], [2, 6], [3, 5]]] :=
  of_decide_eq_true checkedBatch1555.2.2.2.2

end MarkedDeterminantCoverage0
