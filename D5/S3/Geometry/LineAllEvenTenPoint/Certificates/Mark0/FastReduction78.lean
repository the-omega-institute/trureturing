/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction78
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction78.checked1560
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1560 : List Schedule := []

def out1562 : List Schedule := []

def out1563 : List Schedule := []

def out1564 : List Schedule := []

private theorem checkedBatch1560 :
    (decide (fastSearch 0 10 [4, 1, 0, 7, 2, 6, 3, 5] = out1560) = true) ∧
    (decide (fastNext 0 [0, 1, 4, 2, 7, 3, 6, 5] = [[[0], [1, 4], [2, 7], [3], [6], [5]],
      [[0], [1, 4], [2], [7], [3, 6], [5]],
      [[0], [1], [4], [2, 7], [3, 6], [5]],
      [[0, 1, 4], [2, 7], [3, 6], [5]]]) = true) ∧
    (decide (fastSearch 0 11 [4, 1, 0, 2, 7, 3, 6, 5] = out1562) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 1, 7, 3, 2, 6, 5] = out1563) = true) ∧
    (decide (fastSearch 0 11 [4, 1, 0, 7, 3, 2, 6, 5] = out1564) = true) := by decide +kernel

theorem checked1560 : fastSearch 0 10 [4, 1, 0, 7, 2, 6, 3, 5] = out1560 :=
  of_decide_eq_true checkedBatch1560.1

theorem next1561 : fastNext 0 [0, 1, 4, 2, 7, 3, 6, 5] = [[[0], [1, 4], [2, 7], [3], [6], [5]], [[0], [1, 4], [2], [7], [3, 6], [5]], [[0], [1], [4], [2, 7], [3, 6], [5]], [[0, 1, 4], [2, 7], [3, 6], [5]]] :=
  of_decide_eq_true checkedBatch1560.2.1

theorem checked1562 : fastSearch 0 11 [4, 1, 0, 2, 7, 3, 6, 5] = out1562 :=
  of_decide_eq_true checkedBatch1560.2.2.1

theorem checked1563 : fastSearch 0 11 [0, 4, 1, 7, 3, 2, 6, 5] = out1563 :=
  of_decide_eq_true checkedBatch1560.2.2.2.1

theorem checked1564 : fastSearch 0 11 [4, 1, 0, 7, 3, 2, 6, 5] = out1564 :=
  of_decide_eq_true checkedBatch1560.2.2.2.2

def out1566 : List Schedule := []

def out1567 : List Schedule := []

def out1568 : List Schedule := []

def out1569 : List Schedule := []

private theorem checkedBatch1565 :
    (decide (fastNext 0 [0, 1, 4, 2, 3, 7, 5, 6] = [[[0], [1, 4], [2, 3], [7], [5], [6]],
      [[0], [1, 4], [2], [3, 7], [5], [6]],
      [[0], [1], [4], [2, 3, 7], [5], [6]],
      [[0, 1], [4], [2, 3, 7], [5], [6]],
      [[0, 1, 4], [2, 3, 7], [5], [6]],
      [[0], [1, 4], [2], [3], [7], [5, 6]],
      [[0], [1], [4], [2, 3], [7], [5, 6]],
      [[0, 1, 4], [2, 3], [7], [5, 6]],
      [[0], [1], [4], [2], [3, 7], [5, 6]],
      [[0, 1, 4], [2], [3, 7], [5, 6]],
      [[0], [1, 4], [2, 3, 7], [5, 6]],
      [[0, 1, 4], [2, 3, 7], [5, 6]]]) = true) ∧
    (decide (fastSearch 0 12 [4, 2, 1, 0, 3, 7, 5, 6] = out1566) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 2, 1, 7, 5, 3, 6] = out1567) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 1, 7, 4, 5, 3, 6] = out1568) = true) ∧
    (decide (fastSearch 0 11 [0, 1, 7, 4, 2, 5, 3, 6] = out1569) = true) := by decide +kernel

theorem next1565 : fastNext 0 [0, 1, 4, 2, 3, 7, 5, 6] = [[[0], [1, 4], [2, 3], [7], [5], [6]], [[0], [1, 4], [2], [3, 7], [5], [6]], [[0], [1], [4], [2, 3, 7], [5], [6]], [[0, 1], [4], [2, 3, 7], [5], [6]], [[0, 1, 4], [2, 3, 7], [5], [6]], [[0], [1, 4], [2], [3], [7], [5, 6]], [[0], [1], [4], [2, 3], [7], [5, 6]], [[0, 1, 4], [2, 3], [7], [5, 6]], [[0], [1], [4], [2], [3, 7], [5, 6]], [[0, 1, 4], [2], [3, 7], [5, 6]], [[0], [1, 4], [2, 3, 7], [5, 6]], [[0, 1, 4], [2, 3, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch1565.1

theorem checked1566 : fastSearch 0 12 [4, 2, 1, 0, 3, 7, 5, 6] = out1566 :=
  of_decide_eq_true checkedBatch1565.2.1

theorem checked1567 : fastSearch 0 11 [0, 4, 2, 1, 7, 5, 3, 6] = out1567 :=
  of_decide_eq_true checkedBatch1565.2.2.1

theorem checked1568 : fastSearch 0 11 [0, 2, 1, 7, 4, 5, 3, 6] = out1568 :=
  of_decide_eq_true checkedBatch1565.2.2.2.1

theorem checked1569 : fastSearch 0 11 [0, 1, 7, 4, 2, 5, 3, 6] = out1569 :=
  of_decide_eq_true checkedBatch1565.2.2.2.2

def out1570 : List Schedule := []

def out1571 : List Schedule := []

def out1572 : List Schedule := []

def out1573 : List Schedule := []

def out1574 : List Schedule := []

private theorem checkedBatch1570 :
    (decide (fastSearch 0 11 [1, 0, 7, 4, 2, 5, 3, 6] = out1570) = true) ∧
    (decide (fastSearch 0 11 [7, 4, 2, 1, 0, 5, 3, 6] = out1571) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 1, 4, 7, 5, 6, 3] = out1572) = true) ∧
    (decide (fastSearch 0 11 [0, 1, 4, 2, 7, 5, 6, 3] = out1573) = true) ∧
    (decide (fastSearch 0 11 [4, 2, 1, 0, 7, 5, 6, 3] = out1574) = true) := by decide +kernel

theorem checked1570 : fastSearch 0 11 [1, 0, 7, 4, 2, 5, 3, 6] = out1570 :=
  of_decide_eq_true checkedBatch1570.1

theorem checked1571 : fastSearch 0 11 [7, 4, 2, 1, 0, 5, 3, 6] = out1571 :=
  of_decide_eq_true checkedBatch1570.2.1

theorem checked1572 : fastSearch 0 11 [0, 2, 1, 4, 7, 5, 6, 3] = out1572 :=
  of_decide_eq_true checkedBatch1570.2.2.1

theorem checked1573 : fastSearch 0 11 [0, 1, 4, 2, 7, 5, 6, 3] = out1573 :=
  of_decide_eq_true checkedBatch1570.2.2.2.1

theorem checked1574 : fastSearch 0 11 [4, 2, 1, 0, 7, 5, 6, 3] = out1574 :=
  of_decide_eq_true checkedBatch1570.2.2.2.2

def out1575 : List Schedule := []

def out1576 : List Schedule := []

def out1577 : List Schedule := []

def out1579 : List Schedule := []

private theorem checkedBatch1575 :
    (decide (fastSearch 0 11 [0, 1, 2, 7, 4, 5, 6, 3] = out1575) = true) ∧
    (decide (fastSearch 0 11 [2, 1, 0, 7, 4, 5, 6, 3] = out1576) = true) ∧
    (decide (fastSearch 0 11 [7, 4, 2, 1, 0, 5, 6, 3] = out1577) = true) ∧
    (decide (fastNext 0 [0, 1, 2, 4, 7, 5, 3, 6] = [[[0], [1, 2, 4], [7], [5], [3], [6]],
      [[0], [1, 2], [4, 7], [5], [3], [6]],
      [[0], [1], [2, 4, 7], [5], [3], [6]],
      [[0, 1], [2, 4, 7], [5], [3], [6]],
      [[0, 1, 2, 4, 7], [5], [3], [6]],
      [[0], [1, 2], [4], [7], [5], [3, 6]],
      [[0], [1], [2, 4], [7], [5], [3, 6]],
      [[0, 1, 2, 4], [7], [5], [3, 6]],
      [[0], [1], [2], [4, 7], [5], [3, 6]],
      [[0, 1, 2], [4, 7], [5], [3, 6]],
      [[0, 1, 2, 4, 7], [5], [3, 6]]]) = true) ∧
    (decide (fastSearch 0 12 [1, 0, 2, 4, 7, 5, 3, 6] = out1579) = true) := by decide +kernel

theorem checked1575 : fastSearch 0 11 [0, 1, 2, 7, 4, 5, 6, 3] = out1575 :=
  of_decide_eq_true checkedBatch1575.1

theorem checked1576 : fastSearch 0 11 [2, 1, 0, 7, 4, 5, 6, 3] = out1576 :=
  of_decide_eq_true checkedBatch1575.2.1

theorem checked1577 : fastSearch 0 11 [7, 4, 2, 1, 0, 5, 6, 3] = out1577 :=
  of_decide_eq_true checkedBatch1575.2.2.1

theorem next1578 : fastNext 0 [0, 1, 2, 4, 7, 5, 3, 6] = [[[0], [1, 2, 4], [7], [5], [3], [6]], [[0], [1, 2], [4, 7], [5], [3], [6]], [[0], [1], [2, 4, 7], [5], [3], [6]], [[0, 1], [2, 4, 7], [5], [3], [6]], [[0, 1, 2, 4, 7], [5], [3], [6]], [[0], [1, 2], [4], [7], [5], [3, 6]], [[0], [1], [2, 4], [7], [5], [3, 6]], [[0, 1, 2, 4], [7], [5], [3, 6]], [[0], [1], [2], [4, 7], [5], [3, 6]], [[0, 1, 2], [4, 7], [5], [3, 6]], [[0, 1, 2, 4, 7], [5], [3, 6]]] :=
  of_decide_eq_true checkedBatch1575.2.2.2.1

theorem checked1579 : fastSearch 0 12 [1, 0, 2, 4, 7, 5, 3, 6] = out1579 :=
  of_decide_eq_true checkedBatch1575.2.2.2.2

end MarkedDeterminantCoverage0
