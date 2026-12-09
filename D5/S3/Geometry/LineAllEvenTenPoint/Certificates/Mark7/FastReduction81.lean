/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction81
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction81.next1620
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1621 : List Schedule := []

def out1622 : List Schedule := []

def out1623 : List Schedule := []

def out1624 : List Schedule := []

private theorem checkedBatch1620 :
    (decide (fastNext 7 [0, 2, 1, 4, 6, 3, 5, 7] = [[[0, 2], [1, 4], [6], [3], [5], [7]],
      [[0, 2], [1], [4, 6], [3], [5], [7]],
      [[0], [2], [1, 4, 6], [3], [5], [7]],
      [[0, 2], [1], [4], [6], [3, 5], [7]],
      [[0], [2], [1, 4], [6], [3, 5], [7]],
      [[0], [2], [1], [4, 6], [3, 5], [7]],
      [[0, 2], [1, 4, 6], [3, 5], [7]],
      [[0], [2], [1, 4, 6], [3], [5, 7]],
      [[0, 2], [1, 4], [6], [3, 5, 7]],
      [[0, 2], [1], [4, 6], [3, 5, 7]],
      [[0], [2], [1, 4, 6], [3, 5, 7]],
      [[0, 2], [1, 4, 6], [3, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [4, 1, 0, 2, 6, 3, 5, 7] = out1621) = true) ∧
    (decide (fastSearch 7 10 [1, 6, 4, 0, 2, 3, 5, 7] = out1622) = true) ∧
    (decide (fastSearch 7 10 [1, 0, 6, 4, 3, 2, 5, 7] = out1623) = true) ∧
    (decide (fastSearch 7 10 [1, 0, 6, 4, 2, 5, 3, 7] = out1624) = true) := by decide +kernel

theorem next1620 : fastNext 7 [0, 2, 1, 4, 6, 3, 5, 7] = [[[0, 2], [1, 4], [6], [3], [5], [7]], [[0, 2], [1], [4, 6], [3], [5], [7]], [[0], [2], [1, 4, 6], [3], [5], [7]], [[0, 2], [1], [4], [6], [3, 5], [7]], [[0], [2], [1, 4], [6], [3, 5], [7]], [[0], [2], [1], [4, 6], [3, 5], [7]], [[0, 2], [1, 4, 6], [3, 5], [7]], [[0], [2], [1, 4, 6], [3], [5, 7]], [[0, 2], [1, 4], [6], [3, 5, 7]], [[0, 2], [1], [4, 6], [3, 5, 7]], [[0], [2], [1, 4, 6], [3, 5, 7]], [[0, 2], [1, 4, 6], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch1620.1

theorem checked1621 : fastSearch 7 11 [4, 1, 0, 2, 6, 3, 5, 7] = out1621 :=
  of_decide_eq_true checkedBatch1620.2.1

theorem checked1622 : fastSearch 7 10 [1, 6, 4, 0, 2, 3, 5, 7] = out1622 :=
  of_decide_eq_true checkedBatch1620.2.2.1

theorem checked1623 : fastSearch 7 10 [1, 0, 6, 4, 3, 2, 5, 7] = out1623 :=
  of_decide_eq_true checkedBatch1620.2.2.2.1

theorem checked1624 : fastSearch 7 10 [1, 0, 6, 4, 2, 5, 3, 7] = out1624 :=
  of_decide_eq_true checkedBatch1620.2.2.2.2

def out1625 : List Schedule := []

def out1626 : List Schedule := []

def out1627 : List Schedule := []

def out1628 : List Schedule := []

def out1629 : List Schedule := []

private theorem checkedBatch1625 :
    (decide (fastSearch 7 10 [1, 0, 4, 6, 5, 3, 2, 7] = out1625) = true) ∧
    (decide (fastSearch 7 10 [1, 6, 4, 0, 5, 3, 2, 7] = out1626) = true) ∧
    (decide (fastSearch 7 10 [1, 6, 4, 0, 2, 3, 7, 5] = out1627) = true) ∧
    (decide (fastSearch 7 10 [1, 6, 4, 0, 2, 7, 5, 3] = out1628) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 0, 6, 7, 5, 3, 2] = out1629) = true) := by decide +kernel

theorem checked1625 : fastSearch 7 10 [1, 0, 4, 6, 5, 3, 2, 7] = out1625 :=
  of_decide_eq_true checkedBatch1625.1

theorem checked1626 : fastSearch 7 10 [1, 6, 4, 0, 5, 3, 2, 7] = out1626 :=
  of_decide_eq_true checkedBatch1625.2.1

theorem checked1627 : fastSearch 7 10 [1, 6, 4, 0, 2, 3, 7, 5] = out1627 :=
  of_decide_eq_true checkedBatch1625.2.2.1

theorem checked1628 : fastSearch 7 10 [1, 6, 4, 0, 2, 7, 5, 3] = out1628 :=
  of_decide_eq_true checkedBatch1625.2.2.2.1

theorem checked1629 : fastSearch 7 10 [1, 4, 0, 6, 7, 5, 3, 2] = out1629 :=
  of_decide_eq_true checkedBatch1625.2.2.2.2

def out1630 : List Schedule := []

def out1631 : List Schedule := []

def out1633 : List Schedule := []

def out1634 : List Schedule := []

private theorem checkedBatch1630 :
    (decide (fastSearch 7 10 [1, 0, 6, 4, 7, 5, 3, 2] = out1630) = true) ∧
    (decide (fastSearch 7 10 [1, 6, 4, 0, 7, 5, 3, 2] = out1631) = true) ∧
    (decide (fastNext 7 [1, 0, 4, 6, 2, 3, 5, 7] = [[[1], [0, 4, 6], [2], [3], [5], [7]],
      [[1], [0, 4], [6], [2, 3], [5], [7]],
      [[1], [0], [4, 6], [2, 3], [5], [7]],
      [[1], [0, 4], [6], [2], [3, 5], [7]],
      [[1], [0], [4, 6], [2], [3, 5], [7]],
      [[1], [0], [4], [6], [2, 3, 5], [7]],
      [[1], [0, 4, 6], [2, 3, 5], [7]],
      [[1], [0, 4, 6], [2], [3], [5, 7]],
      [[1], [0, 4, 6], [2], [3, 5, 7]],
      [[1], [0, 4], [6], [2, 3, 5, 7]],
      [[1], [0], [4, 6], [2, 3, 5, 7]],
      [[1], [0, 4, 6], [2, 3, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 9 [4, 6, 0, 2, 1, 3, 5, 7] = out1633) = true) ∧
    (decide (fastSearch 7 9 [4, 6, 0, 1, 3, 2, 5, 7] = out1634) = true) := by decide +kernel

theorem checked1630 : fastSearch 7 10 [1, 0, 6, 4, 7, 5, 3, 2] = out1630 :=
  of_decide_eq_true checkedBatch1630.1

theorem checked1631 : fastSearch 7 10 [1, 6, 4, 0, 7, 5, 3, 2] = out1631 :=
  of_decide_eq_true checkedBatch1630.2.1

theorem next1632 : fastNext 7 [1, 0, 4, 6, 2, 3, 5, 7] = [[[1], [0, 4, 6], [2], [3], [5], [7]], [[1], [0, 4], [6], [2, 3], [5], [7]], [[1], [0], [4, 6], [2, 3], [5], [7]], [[1], [0, 4], [6], [2], [3, 5], [7]], [[1], [0], [4, 6], [2], [3, 5], [7]], [[1], [0], [4], [6], [2, 3, 5], [7]], [[1], [0, 4, 6], [2, 3, 5], [7]], [[1], [0, 4, 6], [2], [3], [5, 7]], [[1], [0, 4, 6], [2], [3, 5, 7]], [[1], [0, 4], [6], [2, 3, 5, 7]], [[1], [0], [4, 6], [2, 3, 5, 7]], [[1], [0, 4, 6], [2, 3, 5, 7]]] :=
  of_decide_eq_true checkedBatch1630.2.2.1

theorem checked1633 : fastSearch 7 9 [4, 6, 0, 2, 1, 3, 5, 7] = out1633 :=
  of_decide_eq_true checkedBatch1630.2.2.2.1

theorem checked1634 : fastSearch 7 9 [4, 6, 0, 1, 3, 2, 5, 7] = out1634 :=
  of_decide_eq_true checkedBatch1630.2.2.2.2

def out1635 : List Schedule := []

def out1636 : List Schedule := []

def out1637 : List Schedule := []

def out1638 : List Schedule := []

def out1639 : List Schedule := []

private theorem checkedBatch1635 :
    (decide (fastSearch 7 9 [4, 0, 6, 3, 2, 1, 5, 7] = out1635) = true) ∧
    (decide (fastSearch 7 9 [4, 6, 0, 1, 2, 5, 3, 7] = out1636) = true) ∧
    (decide (fastSearch 7 9 [4, 0, 6, 2, 1, 5, 3, 7] = out1637) = true) ∧
    (decide (fastSearch 7 9 [4, 0, 6, 1, 5, 3, 2, 7] = out1638) = true) ∧
    (decide (fastSearch 7 9 [4, 0, 6, 3, 2, 1, 7, 5] = out1639) = true) := by decide +kernel

theorem checked1635 : fastSearch 7 9 [4, 0, 6, 3, 2, 1, 5, 7] = out1635 :=
  of_decide_eq_true checkedBatch1635.1

theorem checked1636 : fastSearch 7 9 [4, 6, 0, 1, 2, 5, 3, 7] = out1636 :=
  of_decide_eq_true checkedBatch1635.2.1

theorem checked1637 : fastSearch 7 9 [4, 0, 6, 2, 1, 5, 3, 7] = out1637 :=
  of_decide_eq_true checkedBatch1635.2.2.1

theorem checked1638 : fastSearch 7 9 [4, 0, 6, 1, 5, 3, 2, 7] = out1638 :=
  of_decide_eq_true checkedBatch1635.2.2.2.1

theorem checked1639 : fastSearch 7 9 [4, 0, 6, 3, 2, 1, 7, 5] = out1639 :=
  of_decide_eq_true checkedBatch1635.2.2.2.2

end MarkedDeterminantCoverage7
