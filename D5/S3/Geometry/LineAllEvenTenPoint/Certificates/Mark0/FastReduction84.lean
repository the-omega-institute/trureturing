/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction84
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction84.checked1680
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1680 : List Schedule := []

def out1682 : List Schedule := []

def out1683 : List Schedule := []

def out1684 : List Schedule := []

private theorem checkedBatch1680 :
    (decide (fastSearch 0 10 [5, 1, 0, 7, 2, 6, 4, 3] = out1680) = true) ∧
    (decide (fastNext 0 [0, 1, 5, 2, 7, 3, 4, 6] = [[[0], [1, 5], [2, 7], [3], [4], [6]],
      [[0], [1, 5], [2], [7], [3, 4], [6]],
      [[0], [1], [5], [2, 7], [3, 4], [6]],
      [[0, 1, 5], [2, 7], [3, 4], [6]],
      [[0], [1, 5], [2], [7], [3], [4, 6]],
      [[0], [1], [5], [2, 7], [3], [4, 6]],
      [[0, 1, 5], [2, 7], [3], [4, 6]],
      [[0], [1], [5], [2], [7], [3, 4, 6]],
      [[0, 1], [5], [2], [7], [3, 4, 6]],
      [[0, 1, 5], [2], [7], [3, 4, 6]],
      [[0], [1, 5], [2, 7], [3, 4, 6]],
      [[0, 1, 5], [2, 7], [3, 4, 6]]]) = true) ∧
    (decide (fastSearch 0 11 [5, 2, 1, 0, 7, 3, 4, 6] = out1682) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 5, 7, 3, 2, 6, 4] = out1683) = true) ∧
    (decide (fastSearch 0 10 [1, 0, 5, 7, 3, 2, 6, 4] = out1684) = true) := by decide +kernel

theorem checked1680 : fastSearch 0 10 [5, 1, 0, 7, 2, 6, 4, 3] = out1680 :=
  of_decide_eq_true checkedBatch1680.1

theorem next1681 : fastNext 0 [0, 1, 5, 2, 7, 3, 4, 6] = [[[0], [1, 5], [2, 7], [3], [4], [6]], [[0], [1, 5], [2], [7], [3, 4], [6]], [[0], [1], [5], [2, 7], [3, 4], [6]], [[0, 1, 5], [2, 7], [3, 4], [6]], [[0], [1, 5], [2], [7], [3], [4, 6]], [[0], [1], [5], [2, 7], [3], [4, 6]], [[0, 1, 5], [2, 7], [3], [4, 6]], [[0], [1], [5], [2], [7], [3, 4, 6]], [[0, 1], [5], [2], [7], [3, 4, 6]], [[0, 1, 5], [2], [7], [3, 4, 6]], [[0], [1, 5], [2, 7], [3, 4, 6]], [[0, 1, 5], [2, 7], [3, 4, 6]]] :=
  of_decide_eq_true checkedBatch1680.2.1

theorem checked1682 : fastSearch 0 11 [5, 2, 1, 0, 7, 3, 4, 6] = out1682 :=
  of_decide_eq_true checkedBatch1680.2.2.1

theorem checked1683 : fastSearch 0 10 [0, 1, 5, 7, 3, 2, 6, 4] = out1683 :=
  of_decide_eq_true checkedBatch1680.2.2.2.1

theorem checked1684 : fastSearch 0 10 [1, 0, 5, 7, 3, 2, 6, 4] = out1684 :=
  of_decide_eq_true checkedBatch1680.2.2.2.2

def out1685 : List Schedule := []

def out1687 : List Schedule := []

def out1688 : List Schedule := []

def out1689 : List Schedule := []

private theorem checkedBatch1685 :
    (decide (fastSearch 0 10 [5, 1, 0, 7, 3, 2, 6, 4] = out1685) = true) ∧
    (decide (fastNext 0 [0, 1, 5, 2, 3, 7, 6, 4] = [[[0], [1, 5], [2, 3], [7], [6], [4]],
      [[0], [1, 5], [2], [3, 7], [6], [4]],
      [[0], [1], [5], [2, 3, 7], [6], [4]],
      [[0, 1], [5], [2, 3, 7], [6], [4]],
      [[0, 1, 5], [2, 3, 7], [6], [4]]]) = true) ∧
    (decide (fastSearch 0 11 [5, 2, 1, 0, 3, 7, 6, 4] = out1687) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 2, 1, 7, 3, 6, 4] = out1688) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 7, 5, 2, 3, 6, 4] = out1689) = true) := by decide +kernel

theorem checked1685 : fastSearch 0 10 [5, 1, 0, 7, 3, 2, 6, 4] = out1685 :=
  of_decide_eq_true checkedBatch1685.1

theorem next1686 : fastNext 0 [0, 1, 5, 2, 3, 7, 6, 4] = [[[0], [1, 5], [2, 3], [7], [6], [4]], [[0], [1, 5], [2], [3, 7], [6], [4]], [[0], [1], [5], [2, 3, 7], [6], [4]], [[0, 1], [5], [2, 3, 7], [6], [4]], [[0, 1, 5], [2, 3, 7], [6], [4]]] :=
  of_decide_eq_true checkedBatch1685.2.1

theorem checked1687 : fastSearch 0 11 [5, 2, 1, 0, 3, 7, 6, 4] = out1687 :=
  of_decide_eq_true checkedBatch1685.2.2.1

theorem checked1688 : fastSearch 0 10 [0, 5, 2, 1, 7, 3, 6, 4] = out1688 :=
  of_decide_eq_true checkedBatch1685.2.2.2.1

theorem checked1689 : fastSearch 0 10 [0, 1, 7, 5, 2, 3, 6, 4] = out1689 :=
  of_decide_eq_true checkedBatch1685.2.2.2.2

def out1690 : List Schedule := []

def out1691 : List Schedule := []

def out1692 : List Schedule := []

def out1693 : List Schedule := []

def out1694 : List Schedule := []

private theorem checkedBatch1690 :
    (decide (fastSearch 0 10 [1, 0, 7, 5, 2, 3, 6, 4] = out1690) = true) ∧
    (decide (fastSearch 0 10 [7, 5, 2, 1, 0, 3, 6, 4] = out1691) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 1, 5, 7, 6, 3, 4] = out1692) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 5, 2, 7, 6, 3, 4] = out1693) = true) ∧
    (decide (fastSearch 0 10 [5, 2, 1, 0, 7, 6, 3, 4] = out1694) = true) := by decide +kernel

theorem checked1690 : fastSearch 0 10 [1, 0, 7, 5, 2, 3, 6, 4] = out1690 :=
  of_decide_eq_true checkedBatch1690.1

theorem checked1691 : fastSearch 0 10 [7, 5, 2, 1, 0, 3, 6, 4] = out1691 :=
  of_decide_eq_true checkedBatch1690.2.1

theorem checked1692 : fastSearch 0 10 [0, 2, 1, 5, 7, 6, 3, 4] = out1692 :=
  of_decide_eq_true checkedBatch1690.2.2.1

theorem checked1693 : fastSearch 0 10 [0, 1, 5, 2, 7, 6, 3, 4] = out1693 :=
  of_decide_eq_true checkedBatch1690.2.2.2.1

theorem checked1694 : fastSearch 0 10 [5, 2, 1, 0, 7, 6, 3, 4] = out1694 :=
  of_decide_eq_true checkedBatch1690.2.2.2.2

def out1695 : List Schedule := []

def out1696 : List Schedule := []

def out1697 : List Schedule := []

def out1699 : List Schedule := []

private theorem checkedBatch1695 :
    (decide (fastSearch 0 10 [0, 1, 2, 7, 5, 6, 3, 4] = out1695) = true) ∧
    (decide (fastSearch 0 10 [2, 1, 0, 7, 5, 6, 3, 4] = out1696) = true) ∧
    (decide (fastSearch 0 10 [7, 5, 2, 1, 0, 6, 3, 4] = out1697) = true) ∧
    (decide (fastNext 0 [0, 1, 2, 5, 7, 3, 6, 4] = [[[0], [1, 2, 5], [7], [3], [6], [4]],
      [[0], [1, 2], [5, 7], [3], [6], [4]],
      [[0], [1], [2, 5, 7], [3], [6], [4]],
      [[0, 1], [2, 5, 7], [3], [6], [4]],
      [[0, 1, 2, 5, 7], [3], [6], [4]],
      [[0], [1, 2], [5], [7], [3, 6], [4]],
      [[0], [1], [2, 5], [7], [3, 6], [4]],
      [[0, 1, 2, 5], [7], [3, 6], [4]],
      [[0], [1], [2], [5, 7], [3, 6], [4]],
      [[0, 1, 2], [5, 7], [3, 6], [4]],
      [[0, 1, 2, 5, 7], [3, 6], [4]]]) = true) ∧
    (decide (fastSearch 0 11 [2, 1, 0, 5, 7, 3, 6, 4] = out1699) = true) := by decide +kernel

theorem checked1695 : fastSearch 0 10 [0, 1, 2, 7, 5, 6, 3, 4] = out1695 :=
  of_decide_eq_true checkedBatch1695.1

theorem checked1696 : fastSearch 0 10 [2, 1, 0, 7, 5, 6, 3, 4] = out1696 :=
  of_decide_eq_true checkedBatch1695.2.1

theorem checked1697 : fastSearch 0 10 [7, 5, 2, 1, 0, 6, 3, 4] = out1697 :=
  of_decide_eq_true checkedBatch1695.2.2.1

theorem next1698 : fastNext 0 [0, 1, 2, 5, 7, 3, 6, 4] = [[[0], [1, 2, 5], [7], [3], [6], [4]], [[0], [1, 2], [5, 7], [3], [6], [4]], [[0], [1], [2, 5, 7], [3], [6], [4]], [[0, 1], [2, 5, 7], [3], [6], [4]], [[0, 1, 2, 5, 7], [3], [6], [4]], [[0], [1, 2], [5], [7], [3, 6], [4]], [[0], [1], [2, 5], [7], [3, 6], [4]], [[0, 1, 2, 5], [7], [3, 6], [4]], [[0], [1], [2], [5, 7], [3, 6], [4]], [[0, 1, 2], [5, 7], [3, 6], [4]], [[0, 1, 2, 5, 7], [3, 6], [4]]] :=
  of_decide_eq_true checkedBatch1695.2.2.2.1

theorem checked1699 : fastSearch 0 11 [2, 1, 0, 5, 7, 3, 6, 4] = out1699 :=
  of_decide_eq_true checkedBatch1695.2.2.2.2

end MarkedDeterminantCoverage0
