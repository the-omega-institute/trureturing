/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction79
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction79.checked1580
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1580 : List Schedule := []

def out1581 : List Schedule := []

def out1582 : List Schedule := []

def out1584 : List Schedule := []

private theorem checkedBatch1580 :
    (decide (fastSearch 0 12 [2, 1, 0, 4, 7, 5, 3, 6] = out1580) = true) ∧
    (decide (fastSearch 0 12 [0, 4, 2, 1, 7, 5, 3, 6] = out1581) = true) ∧
    (decide (fastSearch 0 12 [4, 2, 1, 0, 7, 5, 3, 6] = out1582) = true) ∧
    (decide (fastNext 0 [0, 1, 2, 4, 3, 5, 7, 6] = [[[0], [1, 2, 4], [3], [5], [7], [6]],
      [[0], [1, 2], [4], [3, 5], [7], [6]],
      [[0], [1], [2, 4], [3, 5], [7], [6]],
      [[0, 1, 2, 4], [3, 5], [7], [6]],
      [[0], [1, 2], [4], [3], [5, 7], [6]],
      [[0], [1], [2, 4], [3], [5, 7], [6]],
      [[0, 1, 2, 4], [3], [5, 7], [6]],
      [[0], [1], [2], [4], [3, 5, 7], [6]],
      [[0, 1], [2], [4], [3, 5, 7], [6]],
      [[0, 1, 2], [4], [3, 5, 7], [6]],
      [[0], [1, 2, 4], [3, 5, 7], [6]],
      [[0, 1, 2, 4], [3, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 13 [2, 1, 0, 4, 3, 5, 7, 6] = out1584) = true) := by decide +kernel

theorem checked1580 : fastSearch 0 12 [2, 1, 0, 4, 7, 5, 3, 6] = out1580 :=
  of_decide_eq_true checkedBatch1580.1

theorem checked1581 : fastSearch 0 12 [0, 4, 2, 1, 7, 5, 3, 6] = out1581 :=
  of_decide_eq_true checkedBatch1580.2.1

theorem checked1582 : fastSearch 0 12 [4, 2, 1, 0, 7, 5, 3, 6] = out1582 :=
  of_decide_eq_true checkedBatch1580.2.2.1

theorem next1583 : fastNext 0 [0, 1, 2, 4, 3, 5, 7, 6] = [[[0], [1, 2, 4], [3], [5], [7], [6]], [[0], [1, 2], [4], [3, 5], [7], [6]], [[0], [1], [2, 4], [3, 5], [7], [6]], [[0, 1, 2, 4], [3, 5], [7], [6]], [[0], [1, 2], [4], [3], [5, 7], [6]], [[0], [1], [2, 4], [3], [5, 7], [6]], [[0, 1, 2, 4], [3], [5, 7], [6]], [[0], [1], [2], [4], [3, 5, 7], [6]], [[0, 1], [2], [4], [3, 5, 7], [6]], [[0, 1, 2], [4], [3, 5, 7], [6]], [[0], [1, 2, 4], [3, 5, 7], [6]], [[0, 1, 2, 4], [3, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch1580.2.2.2.1

theorem checked1584 : fastSearch 0 13 [2, 1, 0, 4, 3, 5, 7, 6] = out1584 :=
  of_decide_eq_true checkedBatch1580.2.2.2.2

def out1585 : List Schedule := []

def out1586 : List Schedule := []

def out1587 : List Schedule := []

def out1588 : List Schedule := []

def out1589 : List Schedule := []

private theorem checkedBatch1585 :
    (decide (fastSearch 0 13 [4, 3, 2, 1, 0, 5, 7, 6] = out1585) = true) ∧
    (decide (fastSearch 0 11 [0, 5, 1, 3, 4, 2, 7, 6] = out1586) = true) ∧
    (decide (fastSearch 0 11 [0, 5, 1, 3, 2, 7, 4, 6] = out1587) = true) ∧
    (decide (fastSearch 0 11 [0, 1, 5, 3, 7, 4, 2, 6] = out1588) = true) ∧
    (decide (fastSearch 0 11 [1, 0, 5, 3, 7, 4, 2, 6] = out1589) = true) := by decide +kernel

theorem checked1585 : fastSearch 0 13 [4, 3, 2, 1, 0, 5, 7, 6] = out1585 :=
  of_decide_eq_true checkedBatch1585.1

theorem checked1586 : fastSearch 0 11 [0, 5, 1, 3, 4, 2, 7, 6] = out1586 :=
  of_decide_eq_true checkedBatch1585.2.1

theorem checked1587 : fastSearch 0 11 [0, 5, 1, 3, 2, 7, 4, 6] = out1587 :=
  of_decide_eq_true checkedBatch1585.2.2.1

theorem checked1588 : fastSearch 0 11 [0, 1, 5, 3, 7, 4, 2, 6] = out1588 :=
  of_decide_eq_true checkedBatch1585.2.2.2.1

theorem checked1589 : fastSearch 0 11 [1, 0, 5, 3, 7, 4, 2, 6] = out1589 :=
  of_decide_eq_true checkedBatch1585.2.2.2.2

def out1590 : List Schedule := []

def out1592 : List Schedule := []

def out1593 : List Schedule := []

def out1594 : List Schedule := []

private theorem checkedBatch1590 :
    (decide (fastSearch 0 11 [5, 1, 0, 3, 7, 4, 2, 6] = out1590) = true) ∧
    (decide (fastNext 0 [0, 1, 5, 3, 2, 4, 7, 6] = [[[0], [1, 5], [3], [2, 4], [7], [6]],
      [[0], [1, 5], [3], [2], [4, 7], [6]],
      [[0], [1], [5], [3], [2, 4, 7], [6]],
      [[0, 1], [5], [3], [2, 4, 7], [6]],
      [[0, 1, 5], [3], [2, 4, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 12 [1, 0, 5, 3, 2, 4, 7, 6] = out1592) = true) ∧
    (decide (fastSearch 0 12 [5, 3, 2, 1, 0, 4, 7, 6] = out1593) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 2, 3, 7, 1, 4, 6] = out1594) = true) := by decide +kernel

theorem checked1590 : fastSearch 0 11 [5, 1, 0, 3, 7, 4, 2, 6] = out1590 :=
  of_decide_eq_true checkedBatch1590.1

theorem next1591 : fastNext 0 [0, 1, 5, 3, 2, 4, 7, 6] = [[[0], [1, 5], [3], [2, 4], [7], [6]], [[0], [1, 5], [3], [2], [4, 7], [6]], [[0], [1], [5], [3], [2, 4, 7], [6]], [[0, 1], [5], [3], [2, 4, 7], [6]], [[0, 1, 5], [3], [2, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch1590.2.1

theorem checked1592 : fastSearch 0 12 [1, 0, 5, 3, 2, 4, 7, 6] = out1592 :=
  of_decide_eq_true checkedBatch1590.2.2.1

theorem checked1593 : fastSearch 0 12 [5, 3, 2, 1, 0, 4, 7, 6] = out1593 :=
  of_decide_eq_true checkedBatch1590.2.2.2.1

theorem checked1594 : fastSearch 0 10 [0, 5, 2, 3, 7, 1, 4, 6] = out1594 :=
  of_decide_eq_true checkedBatch1590.2.2.2.2

def out1595 : List Schedule := []

def out1596 : List Schedule := []

def out1597 : List Schedule := []

def out1599 : List Schedule := []

private theorem checkedBatch1595 :
    (decide (fastSearch 0 10 [0, 5, 2, 3, 1, 7, 6, 4] = out1595) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 5, 3, 7, 1, 6, 4] = out1596) = true) ∧
    (decide (fastSearch 0 10 [5, 2, 0, 3, 7, 1, 6, 4] = out1597) = true) ∧
    (decide (fastNext 0 [0, 2, 5, 3, 1, 7, 4, 6] = [[[0], [2, 5], [3], [1, 7], [4], [6]],
      [[0], [2, 5], [3], [1], [7], [4, 6]],
      [[0], [2], [5], [3], [1, 7], [4, 6]],
      [[0, 2, 5], [3], [1, 7], [4, 6]]]) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 5, 3, 1, 7, 4, 6] = out1599) = true) := by decide +kernel

theorem checked1595 : fastSearch 0 10 [0, 5, 2, 3, 1, 7, 6, 4] = out1595 :=
  of_decide_eq_true checkedBatch1595.1

theorem checked1596 : fastSearch 0 10 [0, 2, 5, 3, 7, 1, 6, 4] = out1596 :=
  of_decide_eq_true checkedBatch1595.2.1

theorem checked1597 : fastSearch 0 10 [5, 2, 0, 3, 7, 1, 6, 4] = out1597 :=
  of_decide_eq_true checkedBatch1595.2.2.1

theorem next1598 : fastNext 0 [0, 2, 5, 3, 1, 7, 4, 6] = [[[0], [2, 5], [3], [1, 7], [4], [6]], [[0], [2, 5], [3], [1], [7], [4, 6]], [[0], [2], [5], [3], [1, 7], [4, 6]], [[0, 2, 5], [3], [1, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch1595.2.2.2.1

theorem checked1599 : fastSearch 0 11 [2, 0, 5, 3, 1, 7, 4, 6] = out1599 :=
  of_decide_eq_true checkedBatch1595.2.2.2.2

end MarkedDeterminantCoverage0
