/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction79
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction79.checked1580
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1580 : List Schedule := []

def out1581 : List Schedule := []

def out1582 : List Schedule := []

def out1584 : List Schedule := []

private theorem checkedBatch1580 :
    (decide (fastSearch 7 10 [2, 1, 0, 6, 4, 5, 3, 7] = out1580) = true) ∧
    (decide (fastSearch 7 10 [1, 2, 6, 0, 4, 5, 3, 7] = out1581) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 6, 0, 4, 7, 5, 3] = out1582) = true) ∧
    (decide (fastNext 7 [1, 2, 0, 6, 4, 3, 5, 7] = [[[1, 2], [0, 6], [4], [3], [5], [7]],
      [[1, 2], [0], [6], [4], [3, 5], [7]],
      [[1], [2], [0, 6], [4], [3, 5], [7]],
      [[1, 2], [0, 6], [4], [3, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [1, 0, 6, 4, 2, 3, 5, 7] = out1584) = true) := by decide +kernel

theorem checked1580 : fastSearch 7 10 [2, 1, 0, 6, 4, 5, 3, 7] = out1580 :=
  of_decide_eq_true checkedBatch1580.1

theorem checked1581 : fastSearch 7 10 [1, 2, 6, 0, 4, 5, 3, 7] = out1581 :=
  of_decide_eq_true checkedBatch1580.2.1

theorem checked1582 : fastSearch 7 10 [2, 1, 6, 0, 4, 7, 5, 3] = out1582 :=
  of_decide_eq_true checkedBatch1580.2.2.1

theorem next1583 : fastNext 7 [1, 2, 0, 6, 4, 3, 5, 7] = [[[1, 2], [0, 6], [4], [3], [5], [7]], [[1, 2], [0], [6], [4], [3, 5], [7]], [[1], [2], [0, 6], [4], [3, 5], [7]], [[1, 2], [0, 6], [4], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch1580.2.2.2.1

theorem checked1584 : fastSearch 7 11 [1, 0, 6, 4, 2, 3, 5, 7] = out1584 :=
  of_decide_eq_true checkedBatch1580.2.2.2.2

def out1585 : List Schedule := []

def out1586 : List Schedule := []

def out1587 : List Schedule := []

def out1588 : List Schedule := []

def out1589 : List Schedule := []

private theorem checkedBatch1585 :
    (decide (fastSearch 7 11 [1, 2, 0, 4, 6, 5, 3, 7] = out1585) = true) ∧
    (decide (fastSearch 7 11 [1, 0, 4, 2, 6, 5, 3, 7] = out1586) = true) ∧
    (decide (fastSearch 7 11 [1, 0, 2, 6, 4, 5, 3, 7] = out1587) = true) ∧
    (decide (fastSearch 7 11 [1, 4, 2, 0, 6, 3, 7, 5] = out1588) = true) ∧
    (decide (fastSearch 7 11 [1, 0, 6, 4, 2, 3, 7, 5] = out1589) = true) := by decide +kernel

theorem checked1585 : fastSearch 7 11 [1, 2, 0, 4, 6, 5, 3, 7] = out1585 :=
  of_decide_eq_true checkedBatch1585.1

theorem checked1586 : fastSearch 7 11 [1, 0, 4, 2, 6, 5, 3, 7] = out1586 :=
  of_decide_eq_true checkedBatch1585.2.1

theorem checked1587 : fastSearch 7 11 [1, 0, 2, 6, 4, 5, 3, 7] = out1587 :=
  of_decide_eq_true checkedBatch1585.2.2.1

theorem checked1588 : fastSearch 7 11 [1, 4, 2, 0, 6, 3, 7, 5] = out1588 :=
  of_decide_eq_true checkedBatch1585.2.2.2.1

theorem checked1589 : fastSearch 7 11 [1, 0, 6, 4, 2, 3, 7, 5] = out1589 :=
  of_decide_eq_true checkedBatch1585.2.2.2.2

def out1590 : List Schedule := []

def out1591 : List Schedule := []

def out1592 : List Schedule := []

def out1593 : List Schedule := []

def out1594 : List Schedule := []

private theorem checkedBatch1590 :
    (decide (fastSearch 7 11 [1, 6, 4, 2, 0, 3, 7, 5] = out1590) = true) ∧
    (decide (fastSearch 7 11 [1, 4, 2, 0, 6, 7, 5, 3] = out1591) = true) ∧
    (decide (fastSearch 7 11 [1, 2, 0, 6, 4, 7, 5, 3] = out1592) = true) ∧
    (decide (fastSearch 7 11 [1, 0, 6, 4, 2, 7, 5, 3] = out1593) = true) ∧
    (decide (fastSearch 7 11 [1, 6, 4, 2, 0, 7, 5, 3] = out1594) = true) := by decide +kernel

theorem checked1590 : fastSearch 7 11 [1, 6, 4, 2, 0, 3, 7, 5] = out1590 :=
  of_decide_eq_true checkedBatch1590.1

theorem checked1591 : fastSearch 7 11 [1, 4, 2, 0, 6, 7, 5, 3] = out1591 :=
  of_decide_eq_true checkedBatch1590.2.1

theorem checked1592 : fastSearch 7 11 [1, 2, 0, 6, 4, 7, 5, 3] = out1592 :=
  of_decide_eq_true checkedBatch1590.2.2.1

theorem checked1593 : fastSearch 7 11 [1, 0, 6, 4, 2, 7, 5, 3] = out1593 :=
  of_decide_eq_true checkedBatch1590.2.2.2.1

theorem checked1594 : fastSearch 7 11 [1, 6, 4, 2, 0, 7, 5, 3] = out1594 :=
  of_decide_eq_true checkedBatch1590.2.2.2.2

def out1596 : List Schedule := []

def out1597 : List Schedule := []

def out1598 : List Schedule := []

def out1599 : List Schedule := []

private theorem checkedBatch1595 :
    (decide (fastNext 7 [1, 0, 2, 4, 6, 3, 5, 7] = [[[1], [0, 2, 4], [6], [3], [5], [7]],
      [[1], [0, 2], [4, 6], [3], [5], [7]],
      [[1], [0], [2, 4, 6], [3], [5], [7]],
      [[1], [0, 2], [4], [6], [3, 5], [7]],
      [[1], [0], [2, 4], [6], [3, 5], [7]],
      [[1], [0], [2], [4, 6], [3, 5], [7]],
      [[1], [0, 2, 4], [6], [3], [5, 7]],
      [[1], [0], [2, 4, 6], [3], [5, 7]],
      [[1], [0, 2, 4, 6], [3], [5, 7]],
      [[1], [0, 2, 4], [6], [3, 5, 7]],
      [[1], [0, 2], [4, 6], [3, 5, 7]],
      [[1], [0], [2, 4, 6], [3, 5, 7]],
      [[1], [0, 2, 4, 6], [3, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 1, 6, 4, 3, 5, 7] = out1596) = true) ∧
    (decide (fastSearch 7 10 [6, 2, 0, 4, 1, 3, 5, 7] = out1597) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 6, 4, 3, 1, 5, 7] = out1598) = true) ∧
    (decide (fastSearch 7 10 [0, 6, 2, 4, 3, 1, 5, 7] = out1599) = true) := by decide +kernel

theorem next1595 : fastNext 7 [1, 0, 2, 4, 6, 3, 5, 7] = [[[1], [0, 2, 4], [6], [3], [5], [7]], [[1], [0, 2], [4, 6], [3], [5], [7]], [[1], [0], [2, 4, 6], [3], [5], [7]], [[1], [0, 2], [4], [6], [3, 5], [7]], [[1], [0], [2, 4], [6], [3, 5], [7]], [[1], [0], [2], [4, 6], [3, 5], [7]], [[1], [0, 2, 4], [6], [3], [5, 7]], [[1], [0], [2, 4, 6], [3], [5, 7]], [[1], [0, 2, 4, 6], [3], [5, 7]], [[1], [0, 2, 4], [6], [3, 5, 7]], [[1], [0, 2], [4, 6], [3, 5, 7]], [[1], [0], [2, 4, 6], [3, 5, 7]], [[1], [0, 2, 4, 6], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch1595.1

theorem checked1596 : fastSearch 7 11 [2, 0, 1, 6, 4, 3, 5, 7] = out1596 :=
  of_decide_eq_true checkedBatch1595.2.1

theorem checked1597 : fastSearch 7 10 [6, 2, 0, 4, 1, 3, 5, 7] = out1597 :=
  of_decide_eq_true checkedBatch1595.2.2.1

theorem checked1598 : fastSearch 7 10 [2, 0, 6, 4, 3, 1, 5, 7] = out1598 :=
  of_decide_eq_true checkedBatch1595.2.2.2.1

theorem checked1599 : fastSearch 7 10 [0, 6, 2, 4, 3, 1, 5, 7] = out1599 :=
  of_decide_eq_true checkedBatch1595.2.2.2.2

end MarkedDeterminantCoverage7
