/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction82
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction82.checked1640
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1640 : List Schedule := []

def out1641 : List Schedule := []

def out1642 : List Schedule := []

def out1643 : List Schedule := []

def out1644 : List Schedule := []

private theorem checkedBatch1640 :
    (decide (fastSearch 0 10 [2, 0, 7, 5, 1, 3, 4, 6] = out1640) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 1, 7, 5, 4, 3, 6] = out1641) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 1, 7, 5, 3, 6, 4] = out1642) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 1, 5, 7, 6, 4, 3] = out1643) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 1, 5, 7, 6, 4, 3] = out1644) = true) := by decide +kernel

theorem checked1640 : fastSearch 0 10 [2, 0, 7, 5, 1, 3, 4, 6] = out1640 :=
  of_decide_eq_true checkedBatch1640.1

theorem checked1641 : fastSearch 0 10 [0, 2, 1, 7, 5, 4, 3, 6] = out1641 :=
  of_decide_eq_true checkedBatch1640.2.1

theorem checked1642 : fastSearch 0 10 [0, 2, 1, 7, 5, 3, 6, 4] = out1642 :=
  of_decide_eq_true checkedBatch1640.2.2.1

theorem checked1643 : fastSearch 0 10 [0, 2, 1, 5, 7, 6, 4, 3] = out1643 :=
  of_decide_eq_true checkedBatch1640.2.2.2.1

theorem checked1644 : fastSearch 0 10 [2, 0, 1, 5, 7, 6, 4, 3] = out1644 :=
  of_decide_eq_true checkedBatch1640.2.2.2.2

def out1645 : List Schedule := []

def out1646 : List Schedule := []

def out1648 : List Schedule := []

def out1649 : List Schedule := []

private theorem checkedBatch1645 :
    (decide (fastSearch 0 10 [0, 2, 7, 5, 1, 6, 4, 3] = out1645) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 7, 5, 1, 6, 4, 3] = out1646) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 5, 7, 3, 4, 6] = [[[0], [2], [1, 5, 7], [3], [4], [6]],
      [[0, 2], [1, 5, 7], [3], [4], [6]],
      [[0], [2], [1, 5], [7], [3, 4], [6]],
      [[0], [2], [1], [5, 7], [3, 4], [6]],
      [[0], [2], [1, 5], [7], [3], [4, 6]],
      [[0], [2], [1], [5, 7], [3], [4, 6]],
      [[0], [2], [1], [5], [7], [3, 4, 6]],
      [[0, 2], [1], [5], [7], [3, 4, 6]],
      [[0], [2], [1, 5, 7], [3, 4, 6]],
      [[0, 2], [1, 5, 7], [3, 4, 6]]]) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 7, 1, 3, 2, 4, 6] = out1648) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 7, 1, 2, 4, 3, 6] = out1649) = true) := by decide +kernel

theorem checked1645 : fastSearch 0 10 [0, 2, 7, 5, 1, 6, 4, 3] = out1645 :=
  of_decide_eq_true checkedBatch1645.1

theorem checked1646 : fastSearch 0 10 [2, 0, 7, 5, 1, 6, 4, 3] = out1646 :=
  of_decide_eq_true checkedBatch1645.2.1

theorem next1647 : fastNext 0 [0, 2, 1, 5, 7, 3, 4, 6] = [[[0], [2], [1, 5, 7], [3], [4], [6]], [[0, 2], [1, 5, 7], [3], [4], [6]], [[0], [2], [1, 5], [7], [3, 4], [6]], [[0], [2], [1], [5, 7], [3, 4], [6]], [[0], [2], [1, 5], [7], [3], [4, 6]], [[0], [2], [1], [5, 7], [3], [4, 6]], [[0], [2], [1], [5], [7], [3, 4, 6]], [[0, 2], [1], [5], [7], [3, 4, 6]], [[0], [2], [1, 5, 7], [3, 4, 6]], [[0, 2], [1, 5, 7], [3, 4, 6]]] :=
  of_decide_eq_true checkedBatch1645.2.2.1

theorem checked1648 : fastSearch 0 9 [0, 5, 7, 1, 3, 2, 4, 6] = out1648 :=
  of_decide_eq_true checkedBatch1645.2.2.2.1

theorem checked1649 : fastSearch 0 9 [0, 5, 7, 1, 2, 4, 3, 6] = out1649 :=
  of_decide_eq_true checkedBatch1645.2.2.2.2

def out1650 : List Schedule := []

def out1651 : List Schedule := []

def out1652 : List Schedule := []

def out1653 : List Schedule := []

def out1654 : List Schedule := []

private theorem checkedBatch1650 :
    (decide (fastSearch 0 9 [0, 5, 1, 7, 4, 3, 2, 6] = out1650) = true) ∧
    (decide (fastSearch 0 9 [5, 0, 1, 7, 4, 3, 2, 6] = out1651) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 7, 1, 2, 3, 6, 4] = out1652) = true) ∧
    (decide (fastSearch 0 9 [5, 0, 7, 1, 3, 2, 6, 4] = out1653) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 1, 7, 2, 6, 4, 3] = out1654) = true) := by decide +kernel

theorem checked1650 : fastSearch 0 9 [0, 5, 1, 7, 4, 3, 2, 6] = out1650 :=
  of_decide_eq_true checkedBatch1650.1

theorem checked1651 : fastSearch 0 9 [5, 0, 1, 7, 4, 3, 2, 6] = out1651 :=
  of_decide_eq_true checkedBatch1650.2.1

theorem checked1652 : fastSearch 0 9 [0, 5, 7, 1, 2, 3, 6, 4] = out1652 :=
  of_decide_eq_true checkedBatch1650.2.2.1

theorem checked1653 : fastSearch 0 9 [5, 0, 7, 1, 3, 2, 6, 4] = out1653 :=
  of_decide_eq_true checkedBatch1650.2.2.2.1

theorem checked1654 : fastSearch 0 9 [0, 5, 1, 7, 2, 6, 4, 3] = out1654 :=
  of_decide_eq_true checkedBatch1650.2.2.2.2

def out1655 : List Schedule := []

def out1656 : List Schedule := []

def out1657 : List Schedule := []

def out1659 : List Schedule := []

private theorem checkedBatch1655 :
    (decide (fastSearch 0 9 [5, 0, 1, 7, 2, 6, 4, 3] = out1655) = true) ∧
    (decide (fastSearch 0 9 [5, 0, 1, 7, 6, 4, 3, 2] = out1656) = true) ∧
    (decide (fastSearch 0 9 [5, 0, 7, 1, 6, 4, 3, 2] = out1657) = true) ∧
    (decide (fastNext 0 [0, 5, 1, 7, 2, 3, 4, 6] = [[[0], [5], [1, 7], [2, 3], [4], [6]],
      [[0], [5], [1, 7], [2], [3, 4], [6]],
      [[0], [5], [1], [7], [2, 3, 4], [6]],
      [[0, 5], [1], [7], [2, 3, 4], [6]],
      [[0], [5], [1, 7], [2], [3], [4, 6]],
      [[0], [5], [1], [7], [2, 3], [4, 6]],
      [[0, 5], [1, 7], [2, 3], [4, 6]],
      [[0], [5], [1], [7], [2], [3, 4, 6]],
      [[0, 5], [1], [7], [2], [3, 4, 6]],
      [[0, 5], [1], [7], [2, 3, 4, 6]],
      [[0, 5], [1, 7], [2, 3, 4, 6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 1, 2, 7, 4, 3, 6] = out1659) = true) := by decide +kernel

theorem checked1655 : fastSearch 0 9 [5, 0, 1, 7, 2, 6, 4, 3] = out1655 :=
  of_decide_eq_true checkedBatch1655.1

theorem checked1656 : fastSearch 0 9 [5, 0, 1, 7, 6, 4, 3, 2] = out1656 :=
  of_decide_eq_true checkedBatch1655.2.1

theorem checked1657 : fastSearch 0 9 [5, 0, 7, 1, 6, 4, 3, 2] = out1657 :=
  of_decide_eq_true checkedBatch1655.2.2.1

theorem next1658 : fastNext 0 [0, 5, 1, 7, 2, 3, 4, 6] = [[[0], [5], [1, 7], [2, 3], [4], [6]], [[0], [5], [1, 7], [2], [3, 4], [6]], [[0], [5], [1], [7], [2, 3, 4], [6]], [[0, 5], [1], [7], [2, 3, 4], [6]], [[0], [5], [1, 7], [2], [3], [4, 6]], [[0], [5], [1], [7], [2, 3], [4, 6]], [[0, 5], [1, 7], [2, 3], [4, 6]], [[0], [5], [1], [7], [2], [3, 4, 6]], [[0, 5], [1], [7], [2], [3, 4, 6]], [[0, 5], [1], [7], [2, 3, 4, 6]], [[0, 5], [1, 7], [2, 3, 4, 6]]] :=
  of_decide_eq_true checkedBatch1655.2.2.2.1

theorem checked1659 : fastSearch 0 10 [0, 5, 1, 2, 7, 4, 3, 6] = out1659 :=
  of_decide_eq_true checkedBatch1655.2.2.2.2

end MarkedDeterminantCoverage0
