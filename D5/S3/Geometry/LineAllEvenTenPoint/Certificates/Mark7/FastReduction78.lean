/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction78
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction78.checked1560
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1560 : List Schedule := []

def out1561 : List Schedule := []

def out1562 : List Schedule := []

def out1564 : List Schedule := []

private theorem checkedBatch1560 :
    (decide (fastSearch 7 11 [1, 0, 6, 3, 4, 7, 5, 2] = out1560) = true) ∧
    (decide (fastSearch 7 11 [0, 6, 3, 1, 4, 7, 5, 2] = out1561) = true) ∧
    (decide (fastSearch 7 11 [6, 3, 1, 0, 4, 7, 5, 2] = out1562) = true) ∧
    (decide (fastNext 7 [0, 1, 3, 6, 4, 2, 5, 7] = [[[0, 1, 3], [6], [4], [2], [5], [7]],
      [[0, 1], [3, 6], [4], [2], [5], [7]],
      [[0], [1, 3, 6], [4], [2], [5], [7]],
      [[0, 1], [3], [6], [4], [2, 5], [7]],
      [[0], [1, 3], [6], [4], [2, 5], [7]],
      [[0], [1], [3, 6], [4], [2, 5], [7]],
      [[0, 1, 3], [6], [4], [2], [5, 7]],
      [[0], [1, 3, 6], [4], [2], [5, 7]],
      [[0, 1, 3, 6], [4], [2], [5, 7]],
      [[0, 1, 3], [6], [4], [2, 5, 7]],
      [[0, 1], [3, 6], [4], [2, 5, 7]],
      [[0], [1, 3, 6], [4], [2, 5, 7]],
      [[0, 1, 3, 6], [4], [2, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 12 [3, 1, 0, 6, 4, 2, 5, 7] = out1564) = true) := by decide +kernel

theorem checked1560 : fastSearch 7 11 [1, 0, 6, 3, 4, 7, 5, 2] = out1560 :=
  of_decide_eq_true checkedBatch1560.1

theorem checked1561 : fastSearch 7 11 [0, 6, 3, 1, 4, 7, 5, 2] = out1561 :=
  of_decide_eq_true checkedBatch1560.2.1

theorem checked1562 : fastSearch 7 11 [6, 3, 1, 0, 4, 7, 5, 2] = out1562 :=
  of_decide_eq_true checkedBatch1560.2.2.1

theorem next1563 : fastNext 7 [0, 1, 3, 6, 4, 2, 5, 7] = [[[0, 1, 3], [6], [4], [2], [5], [7]], [[0, 1], [3, 6], [4], [2], [5], [7]], [[0], [1, 3, 6], [4], [2], [5], [7]], [[0, 1], [3], [6], [4], [2, 5], [7]], [[0], [1, 3], [6], [4], [2, 5], [7]], [[0], [1], [3, 6], [4], [2, 5], [7]], [[0, 1, 3], [6], [4], [2], [5, 7]], [[0], [1, 3, 6], [4], [2], [5, 7]], [[0, 1, 3, 6], [4], [2], [5, 7]], [[0, 1, 3], [6], [4], [2, 5, 7]], [[0, 1], [3, 6], [4], [2, 5, 7]], [[0], [1, 3, 6], [4], [2, 5, 7]], [[0, 1, 3, 6], [4], [2, 5, 7]]] :=
  of_decide_eq_true checkedBatch1560.2.2.2.1

theorem checked1564 : fastSearch 7 12 [3, 1, 0, 6, 4, 2, 5, 7] = out1564 :=
  of_decide_eq_true checkedBatch1560.2.2.2.2

def out1565 : List Schedule := []

def out1566 : List Schedule := []

def out1567 : List Schedule := []

def out1569 : List Schedule := []

private theorem checkedBatch1565 :
    (decide (fastSearch 7 12 [3, 1, 0, 2, 4, 6, 7, 5] = out1565) = true) ∧
    (decide (fastSearch 7 12 [0, 1, 3, 6, 4, 2, 7, 5] = out1566) = true) ∧
    (decide (fastSearch 7 12 [3, 1, 0, 6, 4, 2, 7, 5] = out1567) = true) ∧
    (decide (fastNext 7 [0, 1, 3, 2, 4, 6, 5, 7] = [[[0, 1, 3], [2], [4], [6], [5], [7]],
      [[0, 1], [3], [2, 4], [6], [5], [7]],
      [[0], [1, 3], [2, 4], [6], [5], [7]],
      [[0, 1], [3], [2], [4, 6], [5], [7]],
      [[0], [1, 3], [2], [4, 6], [5], [7]],
      [[0], [1], [3], [2, 4, 6], [5], [7]],
      [[0, 1, 3], [2, 4, 6], [5], [7]],
      [[0, 1, 3], [2], [4], [6], [5, 7]],
      [[0], [1], [3], [2, 4, 6], [5, 7]],
      [[0, 1, 3], [2, 4, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [4, 0, 2, 3, 1, 6, 5, 7] = out1569) = true) := by decide +kernel

theorem checked1565 : fastSearch 7 12 [3, 1, 0, 2, 4, 6, 7, 5] = out1565 :=
  of_decide_eq_true checkedBatch1565.1

theorem checked1566 : fastSearch 7 12 [0, 1, 3, 6, 4, 2, 7, 5] = out1566 :=
  of_decide_eq_true checkedBatch1565.2.1

theorem checked1567 : fastSearch 7 12 [3, 1, 0, 6, 4, 2, 7, 5] = out1567 :=
  of_decide_eq_true checkedBatch1565.2.2.1

theorem next1568 : fastNext 7 [0, 1, 3, 2, 4, 6, 5, 7] = [[[0, 1, 3], [2], [4], [6], [5], [7]], [[0, 1], [3], [2, 4], [6], [5], [7]], [[0], [1, 3], [2, 4], [6], [5], [7]], [[0, 1], [3], [2], [4, 6], [5], [7]], [[0], [1, 3], [2], [4, 6], [5], [7]], [[0], [1], [3], [2, 4, 6], [5], [7]], [[0, 1, 3], [2, 4, 6], [5], [7]], [[0, 1, 3], [2], [4], [6], [5, 7]], [[0], [1], [3], [2, 4, 6], [5, 7]], [[0, 1, 3], [2, 4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch1565.2.2.2.1

theorem checked1569 : fastSearch 7 11 [4, 0, 2, 3, 1, 6, 5, 7] = out1569 :=
  of_decide_eq_true checkedBatch1565.2.2.2.2

def out1570 : List Schedule := []

def out1571 : List Schedule := []

def out1572 : List Schedule := []

def out1574 : List Schedule := []

private theorem checkedBatch1570 :
    (decide (fastSearch 7 11 [4, 0, 2, 1, 6, 3, 5, 7] = out1570) = true) ∧
    (decide (fastSearch 7 11 [0, 4, 2, 6, 3, 1, 5, 7] = out1571) = true) ∧
    (decide (fastSearch 7 11 [0, 4, 2, 6, 3, 1, 7, 5] = out1572) = true) ∧
    (decide (fastNext 7 [0, 4, 2, 1, 3, 6, 5, 7] = [[[0, 4], [2], [1, 3], [6], [5], [7]],
      [[0, 4], [2], [1], [3, 6], [5], [7]],
      [[0], [4], [2], [1, 3, 6], [5], [7]],
      [[0], [4], [2], [1, 3, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 2, 6, 0, 3, 5, 7] = out1574) = true) := by decide +kernel

theorem checked1570 : fastSearch 7 11 [4, 0, 2, 1, 6, 3, 5, 7] = out1570 :=
  of_decide_eq_true checkedBatch1570.1

theorem checked1571 : fastSearch 7 11 [0, 4, 2, 6, 3, 1, 5, 7] = out1571 :=
  of_decide_eq_true checkedBatch1570.2.1

theorem checked1572 : fastSearch 7 11 [0, 4, 2, 6, 3, 1, 7, 5] = out1572 :=
  of_decide_eq_true checkedBatch1570.2.2.1

theorem next1573 : fastNext 7 [0, 4, 2, 1, 3, 6, 5, 7] = [[[0, 4], [2], [1, 3], [6], [5], [7]], [[0, 4], [2], [1], [3, 6], [5], [7]], [[0], [4], [2], [1, 3, 6], [5], [7]], [[0], [4], [2], [1, 3, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch1570.2.2.2.1

theorem checked1574 : fastSearch 7 10 [4, 1, 2, 6, 0, 3, 5, 7] = out1574 :=
  of_decide_eq_true checkedBatch1570.2.2.2.2

def out1575 : List Schedule := []

def out1576 : List Schedule := []

def out1577 : List Schedule := []

def out1579 : List Schedule := []

private theorem checkedBatch1575 :
    (decide (fastSearch 7 10 [4, 1, 2, 0, 6, 5, 3, 7] = out1575) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 2, 6, 0, 5, 3, 7] = out1576) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 2, 6, 0, 7, 5, 3] = out1577) = true) ∧
    (decide (fastNext 7 [1, 4, 2, 0, 6, 3, 5, 7] = [[[1, 4], [2], [0, 6], [3], [5], [7]],
      [[1, 4], [2], [0], [6], [3, 5], [7]],
      [[1], [4], [2], [0, 6], [3, 5], [7]],
      [[1, 4], [2], [0, 6], [3, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 6, 0, 4, 3, 5, 7] = out1579) = true) := by decide +kernel

theorem checked1575 : fastSearch 7 10 [4, 1, 2, 0, 6, 5, 3, 7] = out1575 :=
  of_decide_eq_true checkedBatch1575.1

theorem checked1576 : fastSearch 7 10 [1, 4, 2, 6, 0, 5, 3, 7] = out1576 :=
  of_decide_eq_true checkedBatch1575.2.1

theorem checked1577 : fastSearch 7 10 [4, 1, 2, 6, 0, 7, 5, 3] = out1577 :=
  of_decide_eq_true checkedBatch1575.2.2.1

theorem next1578 : fastNext 7 [1, 4, 2, 0, 6, 3, 5, 7] = [[[1, 4], [2], [0, 6], [3], [5], [7]], [[1, 4], [2], [0], [6], [3, 5], [7]], [[1], [4], [2], [0, 6], [3, 5], [7]], [[1, 4], [2], [0, 6], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch1575.2.2.2.1

theorem checked1579 : fastSearch 7 10 [2, 1, 6, 0, 4, 3, 5, 7] = out1579 :=
  of_decide_eq_true checkedBatch1575.2.2.2.2

end MarkedDeterminantCoverage7
