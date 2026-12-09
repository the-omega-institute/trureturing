/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction84
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction84.checked1680
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1680 : List Schedule := []

def out1681 : List Schedule := []

def out1682 : List Schedule := []

def out1683 : List Schedule := []

private theorem checkedBatch1680 :
    (decide (fastSearch 7 11 [4, 1, 0, 2, 6, 7, 5, 3] = out1680) = true) ∧
    (decide (fastSearch 7 11 [1, 0, 4, 6, 2, 7, 5, 3] = out1681) = true) ∧
    (decide (fastSearch 7 11 [0, 4, 1, 6, 2, 7, 5, 3] = out1682) = true) ∧
    (decide (fastSearch 7 11 [4, 1, 0, 6, 2, 7, 5, 3] = out1683) = true) ∧
    (decide (fastNext 7 [0, 1, 4, 2, 6, 3, 5, 7] = [[[0, 1, 4], [2], [6], [3], [5], [7]],
      [[0, 1], [4], [2, 6], [3], [5], [7]],
      [[0], [1, 4], [2, 6], [3], [5], [7]],
      [[0, 1], [4], [2], [6], [3, 5], [7]],
      [[0], [1, 4], [2], [6], [3, 5], [7]],
      [[0], [1], [4], [2, 6], [3, 5], [7]],
      [[0, 1, 4], [2, 6], [3, 5], [7]],
      [[0, 1, 4], [2], [6], [3], [5, 7]],
      [[0, 1, 4], [2], [6], [3, 5, 7]],
      [[0, 1], [4], [2, 6], [3, 5, 7]],
      [[0], [1, 4], [2, 6], [3, 5, 7]],
      [[0, 1, 4], [2, 6], [3, 5, 7]]]) = true) := by decide +kernel

theorem checked1680 : fastSearch 7 11 [4, 1, 0, 2, 6, 7, 5, 3] = out1680 :=
  of_decide_eq_true checkedBatch1680.1

theorem checked1681 : fastSearch 7 11 [1, 0, 4, 6, 2, 7, 5, 3] = out1681 :=
  of_decide_eq_true checkedBatch1680.2.1

theorem checked1682 : fastSearch 7 11 [0, 4, 1, 6, 2, 7, 5, 3] = out1682 :=
  of_decide_eq_true checkedBatch1680.2.2.1

theorem checked1683 : fastSearch 7 11 [4, 1, 0, 6, 2, 7, 5, 3] = out1683 :=
  of_decide_eq_true checkedBatch1680.2.2.2.1

theorem next1684 : fastNext 7 [0, 1, 4, 2, 6, 3, 5, 7] = [[[0, 1, 4], [2], [6], [3], [5], [7]], [[0, 1], [4], [2, 6], [3], [5], [7]], [[0], [1, 4], [2, 6], [3], [5], [7]], [[0, 1], [4], [2], [6], [3, 5], [7]], [[0], [1, 4], [2], [6], [3, 5], [7]], [[0], [1], [4], [2, 6], [3, 5], [7]], [[0, 1, 4], [2, 6], [3, 5], [7]], [[0, 1, 4], [2], [6], [3], [5, 7]], [[0, 1, 4], [2], [6], [3, 5, 7]], [[0, 1], [4], [2, 6], [3, 5, 7]], [[0], [1, 4], [2, 6], [3, 5, 7]], [[0, 1, 4], [2, 6], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch1680.2.2.2.2

def out1685 : List Schedule := []

def out1686 : List Schedule := []

def out1687 : List Schedule := []

def out1688 : List Schedule := []

def out1689 : List Schedule := []

private theorem checkedBatch1685 :
    (decide (fastSearch 7 12 [2, 1, 0, 4, 3, 6, 7, 5] = out1685) = true) ∧
    (decide (fastSearch 7 12 [0, 4, 2, 1, 3, 6, 7, 5] = out1686) = true) ∧
    (decide (fastSearch 7 12 [4, 2, 1, 0, 3, 6, 7, 5] = out1687) = true) ∧
    (decide (fastSearch 7 12 [1, 0, 4, 2, 6, 3, 7, 5] = out1688) = true) ∧
    (decide (fastSearch 7 12 [4, 2, 1, 0, 6, 3, 7, 5] = out1689) = true) := by decide +kernel

theorem checked1685 : fastSearch 7 12 [2, 1, 0, 4, 3, 6, 7, 5] = out1685 :=
  of_decide_eq_true checkedBatch1685.1

theorem checked1686 : fastSearch 7 12 [0, 4, 2, 1, 3, 6, 7, 5] = out1686 :=
  of_decide_eq_true checkedBatch1685.2.1

theorem checked1687 : fastSearch 7 12 [4, 2, 1, 0, 3, 6, 7, 5] = out1687 :=
  of_decide_eq_true checkedBatch1685.2.2.1

theorem checked1688 : fastSearch 7 12 [1, 0, 4, 2, 6, 3, 7, 5] = out1688 :=
  of_decide_eq_true checkedBatch1685.2.2.2.1

theorem checked1689 : fastSearch 7 12 [4, 2, 1, 0, 6, 3, 7, 5] = out1689 :=
  of_decide_eq_true checkedBatch1685.2.2.2.2

def out1691 : List Schedule := []

def out1692 : List Schedule := []

def out1693 : List Schedule := []

def out1694 : List Schedule := []

private theorem checkedBatch1690 :
    (decide (fastNext 7 [0, 1, 2, 4, 3, 6, 5, 7] = [[[0, 1, 2], [4], [3], [6], [5], [7]],
      [[0, 1], [2, 4], [3], [6], [5], [7]],
      [[0], [1, 2, 4], [3], [6], [5], [7]],
      [[0, 1], [2], [4], [3, 6], [5], [7]],
      [[0], [1, 2], [4], [3, 6], [5], [7]],
      [[0], [1], [2, 4], [3, 6], [5], [7]],
      [[0, 1, 2], [4], [3], [6], [5, 7]],
      [[0], [1, 2, 4], [3], [6], [5, 7]],
      [[0, 1, 2, 4], [3], [6], [5, 7]],
      [[0, 1], [2, 4], [3, 6], [5, 7]],
      [[0, 1, 2, 4], [3, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 4, 1, 6, 0, 3, 5, 7] = out1691) = true) ∧
    (decide (fastSearch 7 11 [2, 4, 1, 0, 6, 5, 3, 7] = out1692) = true) ∧
    (decide (fastSearch 7 11 [2, 1, 4, 6, 0, 5, 3, 7] = out1693) = true) ∧
    (decide (fastSearch 7 11 [2, 4, 1, 6, 0, 7, 5, 3] = out1694) = true) := by decide +kernel

theorem next1690 : fastNext 7 [0, 1, 2, 4, 3, 6, 5, 7] = [[[0, 1, 2], [4], [3], [6], [5], [7]], [[0, 1], [2, 4], [3], [6], [5], [7]], [[0], [1, 2, 4], [3], [6], [5], [7]], [[0, 1], [2], [4], [3, 6], [5], [7]], [[0], [1, 2], [4], [3, 6], [5], [7]], [[0], [1], [2, 4], [3, 6], [5], [7]], [[0, 1, 2], [4], [3], [6], [5, 7]], [[0], [1, 2, 4], [3], [6], [5, 7]], [[0, 1, 2, 4], [3], [6], [5, 7]], [[0, 1], [2, 4], [3, 6], [5, 7]], [[0, 1, 2, 4], [3, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch1690.1

theorem checked1691 : fastSearch 7 11 [2, 4, 1, 6, 0, 3, 5, 7] = out1691 :=
  of_decide_eq_true checkedBatch1690.2.1

theorem checked1692 : fastSearch 7 11 [2, 4, 1, 0, 6, 5, 3, 7] = out1692 :=
  of_decide_eq_true checkedBatch1690.2.2.1

theorem checked1693 : fastSearch 7 11 [2, 1, 4, 6, 0, 5, 3, 7] = out1693 :=
  of_decide_eq_true checkedBatch1690.2.2.2.1

theorem checked1694 : fastSearch 7 11 [2, 4, 1, 6, 0, 7, 5, 3] = out1694 :=
  of_decide_eq_true checkedBatch1690.2.2.2.2

def out1697 : List Schedule := []

def out1698 : List Schedule := []

def out1699 : List Schedule := []

private theorem checkedBatch1695 :
    (decide (fastNext 7 [2, 1, 4, 0, 6, 3, 5, 7] = [[[2], [1, 4], [0, 6], [3], [5], [7]],
      [[2], [1, 4], [0], [6], [3, 5], [7]],
      [[2], [1], [4], [0, 6], [3, 5], [7]],
      [[2], [1, 4], [0, 6], [3, 5, 7]]]) = true) ∧
    (decide (fastNext 7 [2, 1, 0, 4, 3, 6, 5, 7] = [[[2], [1], [0, 4], [3, 6], [5], [7]]]) = true) ∧
    (decide (fastSearch 7 11 [4, 1, 3, 0, 6, 2, 5, 7] = out1697) = true) ∧
    (decide (fastSearch 7 11 [4, 1, 0, 6, 3, 2, 5, 7] = out1698) = true) ∧
    (decide (fastSearch 7 11 [1, 4, 6, 3, 0, 2, 5, 7] = out1699) = true) := by decide +kernel

theorem next1695 : fastNext 7 [2, 1, 4, 0, 6, 3, 5, 7] = [[[2], [1, 4], [0, 6], [3], [5], [7]], [[2], [1, 4], [0], [6], [3, 5], [7]], [[2], [1], [4], [0, 6], [3, 5], [7]], [[2], [1, 4], [0, 6], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch1695.1

theorem next1696 : fastNext 7 [2, 1, 0, 4, 3, 6, 5, 7] = [[[2], [1], [0, 4], [3, 6], [5], [7]]] :=
  of_decide_eq_true checkedBatch1695.2.1

theorem checked1697 : fastSearch 7 11 [4, 1, 3, 0, 6, 2, 5, 7] = out1697 :=
  of_decide_eq_true checkedBatch1695.2.2.1

theorem checked1698 : fastSearch 7 11 [4, 1, 0, 6, 3, 2, 5, 7] = out1698 :=
  of_decide_eq_true checkedBatch1695.2.2.2.1

theorem checked1699 : fastSearch 7 11 [1, 4, 6, 3, 0, 2, 5, 7] = out1699 :=
  of_decide_eq_true checkedBatch1695.2.2.2.2

end MarkedDeterminantCoverage7
