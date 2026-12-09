/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction82
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction82.checked1640
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1640 : List Schedule := []

def out1641 : List Schedule := []

def out1642 : List Schedule := []

def out1643 : List Schedule := []

private theorem checkedBatch1640 :
    (decide (fastSearch 7 9 [4, 6, 0, 2, 1, 7, 5, 3] = out1640) = true) ∧
    (decide (fastSearch 7 9 [4, 6, 0, 1, 7, 5, 3, 2] = out1641) = true) ∧
    (decide (fastSearch 7 9 [4, 0, 6, 7, 5, 3, 2, 1] = out1642) = true) ∧
    (decide (fastSearch 7 9 [4, 6, 0, 7, 5, 3, 2, 1] = out1643) = true) ∧
    (decide (fastNext 7 [4, 0, 6, 1, 2, 3, 5, 7] = [[[4], [0, 6], [1, 2], [3], [5], [7]],
      [[4], [0, 6], [1], [2, 3], [5], [7]],
      [[4], [0], [6], [1, 2, 3], [5], [7]],
      [[4], [0, 6], [1], [2], [3, 5], [7]],
      [[4], [0], [6], [1, 2], [3, 5], [7]],
      [[4], [0], [6], [1], [2, 3, 5], [7]],
      [[4], [0], [6], [1, 2, 3], [5, 7]],
      [[4], [0, 6], [1, 2], [3, 5, 7]],
      [[4], [0, 6], [1], [2, 3, 5, 7]],
      [[4], [0], [6], [1, 2, 3, 5, 7]],
      [[4], [0, 6], [1, 2, 3, 5, 7]]]) = true) := by decide +kernel

theorem checked1640 : fastSearch 7 9 [4, 6, 0, 2, 1, 7, 5, 3] = out1640 :=
  of_decide_eq_true checkedBatch1640.1

theorem checked1641 : fastSearch 7 9 [4, 6, 0, 1, 7, 5, 3, 2] = out1641 :=
  of_decide_eq_true checkedBatch1640.2.1

theorem checked1642 : fastSearch 7 9 [4, 0, 6, 7, 5, 3, 2, 1] = out1642 :=
  of_decide_eq_true checkedBatch1640.2.2.1

theorem checked1643 : fastSearch 7 9 [4, 6, 0, 7, 5, 3, 2, 1] = out1643 :=
  of_decide_eq_true checkedBatch1640.2.2.2.1

theorem next1644 : fastNext 7 [4, 0, 6, 1, 2, 3, 5, 7] = [[[4], [0, 6], [1, 2], [3], [5], [7]], [[4], [0, 6], [1], [2, 3], [5], [7]], [[4], [0], [6], [1, 2, 3], [5], [7]], [[4], [0, 6], [1], [2], [3, 5], [7]], [[4], [0], [6], [1, 2], [3, 5], [7]], [[4], [0], [6], [1], [2, 3, 5], [7]], [[4], [0], [6], [1, 2, 3], [5, 7]], [[4], [0, 6], [1, 2], [3, 5, 7]], [[4], [0, 6], [1], [2, 3, 5, 7]], [[4], [0], [6], [1, 2, 3, 5, 7]], [[4], [0, 6], [1, 2, 3, 5, 7]]] :=
  of_decide_eq_true checkedBatch1640.2.2.2.2

def out1645 : List Schedule := []

def out1646 : List Schedule := []

def out1647 : List Schedule := []

def out1648 : List Schedule := []

def out1649 : List Schedule := []

private theorem checkedBatch1645 :
    (decide (fastSearch 7 10 [4, 0, 1, 6, 3, 2, 5, 7] = out1645) = true) ∧
    (decide (fastSearch 7 10 [0, 4, 6, 1, 3, 2, 5, 7] = out1646) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 1, 6, 2, 5, 3, 7] = out1647) = true) ∧
    (decide (fastSearch 7 9 [6, 4, 0, 1, 2, 5, 3, 7] = out1648) = true) ∧
    (decide (fastSearch 7 9 [0, 6, 4, 2, 1, 5, 3, 7] = out1649) = true) := by decide +kernel

theorem checked1645 : fastSearch 7 10 [4, 0, 1, 6, 3, 2, 5, 7] = out1645 :=
  of_decide_eq_true checkedBatch1645.1

theorem checked1646 : fastSearch 7 10 [0, 4, 6, 1, 3, 2, 5, 7] = out1646 :=
  of_decide_eq_true checkedBatch1645.2.1

theorem checked1647 : fastSearch 7 10 [4, 0, 1, 6, 2, 5, 3, 7] = out1647 :=
  of_decide_eq_true checkedBatch1645.2.2.1

theorem checked1648 : fastSearch 7 9 [6, 4, 0, 1, 2, 5, 3, 7] = out1648 :=
  of_decide_eq_true checkedBatch1645.2.2.2.1

theorem checked1649 : fastSearch 7 9 [0, 6, 4, 2, 1, 5, 3, 7] = out1649 :=
  of_decide_eq_true checkedBatch1645.2.2.2.2

def out1650 : List Schedule := []

def out1651 : List Schedule := []

def out1652 : List Schedule := []

def out1653 : List Schedule := []

def out1654 : List Schedule := []

private theorem checkedBatch1650 :
    (decide (fastSearch 7 9 [4, 0, 6, 1, 5, 2, 3, 7] = out1650) = true) ∧
    (decide (fastSearch 7 9 [0, 6, 4, 1, 5, 2, 3, 7] = out1651) = true) ∧
    (decide (fastSearch 7 9 [6, 4, 0, 5, 2, 1, 3, 7] = out1652) = true) ∧
    (decide (fastSearch 7 9 [6, 4, 0, 1, 2, 5, 7, 3] = out1653) = true) ∧
    (decide (fastSearch 7 9 [6, 4, 0, 5, 2, 1, 7, 3] = out1654) = true) := by decide +kernel

theorem checked1650 : fastSearch 7 9 [4, 0, 6, 1, 5, 2, 3, 7] = out1650 :=
  of_decide_eq_true checkedBatch1650.1

theorem checked1651 : fastSearch 7 9 [0, 6, 4, 1, 5, 2, 3, 7] = out1651 :=
  of_decide_eq_true checkedBatch1650.2.1

theorem checked1652 : fastSearch 7 9 [6, 4, 0, 5, 2, 1, 3, 7] = out1652 :=
  of_decide_eq_true checkedBatch1650.2.2.1

theorem checked1653 : fastSearch 7 9 [6, 4, 0, 1, 2, 5, 7, 3] = out1653 :=
  of_decide_eq_true checkedBatch1650.2.2.2.1

theorem checked1654 : fastSearch 7 9 [6, 4, 0, 5, 2, 1, 7, 3] = out1654 :=
  of_decide_eq_true checkedBatch1650.2.2.2.2

def out1656 : List Schedule := []

def out1657 : List Schedule := []

def out1658 : List Schedule := []

def out1659 : List Schedule := []

private theorem checkedBatch1655 :
    (decide (fastNext 7 [0, 4, 6, 1, 2, 5, 3, 7] = [[[0, 4, 6], [1], [2], [5], [3], [7]],
      [[0, 4], [6], [1, 2], [5], [3], [7]],
      [[0], [4, 6], [1, 2], [5], [3], [7]],
      [[0, 4], [6], [1], [2, 5], [3], [7]],
      [[0], [4, 6], [1], [2, 5], [3], [7]],
      [[0], [4], [6], [1, 2, 5], [3], [7]],
      [[0, 4, 6], [1, 2, 5], [3], [7]],
      [[0, 4, 6], [1], [2], [5], [3, 7]],
      [[0], [4], [6], [1, 2, 5], [3, 7]],
      [[0, 4, 6], [1, 2, 5], [3, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [0, 4, 1, 6, 5, 3, 2, 7] = out1656) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 6, 1, 5, 3, 2, 7] = out1657) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 6, 1, 3, 2, 7, 5] = out1658) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 6, 1, 2, 7, 5, 3] = out1659) = true) := by decide +kernel

theorem next1655 : fastNext 7 [0, 4, 6, 1, 2, 5, 3, 7] = [[[0, 4, 6], [1], [2], [5], [3], [7]], [[0, 4], [6], [1, 2], [5], [3], [7]], [[0], [4, 6], [1, 2], [5], [3], [7]], [[0, 4], [6], [1], [2, 5], [3], [7]], [[0], [4, 6], [1], [2, 5], [3], [7]], [[0], [4], [6], [1, 2, 5], [3], [7]], [[0, 4, 6], [1, 2, 5], [3], [7]], [[0, 4, 6], [1], [2], [5], [3, 7]], [[0], [4], [6], [1, 2, 5], [3, 7]], [[0, 4, 6], [1, 2, 5], [3, 7]]] :=
  of_decide_eq_true checkedBatch1655.1

theorem checked1656 : fastSearch 7 10 [0, 4, 1, 6, 5, 3, 2, 7] = out1656 :=
  of_decide_eq_true checkedBatch1655.2.1

theorem checked1657 : fastSearch 7 10 [4, 0, 6, 1, 5, 3, 2, 7] = out1657 :=
  of_decide_eq_true checkedBatch1655.2.2.1

theorem checked1658 : fastSearch 7 10 [4, 0, 6, 1, 3, 2, 7, 5] = out1658 :=
  of_decide_eq_true checkedBatch1655.2.2.2.1

theorem checked1659 : fastSearch 7 10 [4, 0, 6, 1, 2, 7, 5, 3] = out1659 :=
  of_decide_eq_true checkedBatch1655.2.2.2.2

end MarkedDeterminantCoverage7
