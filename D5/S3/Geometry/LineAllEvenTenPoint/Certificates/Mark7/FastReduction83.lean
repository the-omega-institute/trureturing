/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction83
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction83.checked1660
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1660 : List Schedule := []

def out1661 : List Schedule := []

def out1662 : List Schedule := []

def out1664 : List Schedule := []

private theorem checkedBatch1660 :
    (decide (fastSearch 7 10 [4, 0, 1, 6, 7, 5, 3, 2] = out1660) = true) ∧
    (decide (fastSearch 7 10 [0, 4, 6, 1, 7, 5, 3, 2] = out1661) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 6, 1, 7, 5, 3, 2] = out1662) = true) ∧
    (decide (fastNext 7 [0, 4, 1, 6, 2, 3, 5, 7] = [[[0, 4], [1, 6], [2], [3], [5], [7]],
      [[0, 4], [1], [6], [2, 3], [5], [7]],
      [[0], [4], [1, 6], [2, 3], [5], [7]],
      [[0, 4], [1], [6], [2], [3, 5], [7]],
      [[0], [4], [1, 6], [2], [3, 5], [7]],
      [[0], [4], [1], [6], [2, 3, 5], [7]],
      [[0, 4], [1, 6], [2, 3, 5], [7]],
      [[0, 4], [1, 6], [2, 3], [5, 7]],
      [[0, 4], [1, 6], [2], [3, 5, 7]],
      [[0, 4], [1], [6], [2, 3, 5, 7]],
      [[0], [4], [1, 6], [2, 3, 5, 7]],
      [[0, 4], [1, 6], [2, 3, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [0, 4, 6, 2, 1, 5, 3, 7] = out1664) = true) := by decide +kernel

theorem checked1660 : fastSearch 7 10 [4, 0, 1, 6, 7, 5, 3, 2] = out1660 :=
  of_decide_eq_true checkedBatch1660.1

theorem checked1661 : fastSearch 7 10 [0, 4, 6, 1, 7, 5, 3, 2] = out1661 :=
  of_decide_eq_true checkedBatch1660.2.1

theorem checked1662 : fastSearch 7 10 [4, 0, 6, 1, 7, 5, 3, 2] = out1662 :=
  of_decide_eq_true checkedBatch1660.2.2.1

theorem next1663 : fastNext 7 [0, 4, 1, 6, 2, 3, 5, 7] = [[[0, 4], [1, 6], [2], [3], [5], [7]], [[0, 4], [1], [6], [2, 3], [5], [7]], [[0], [4], [1, 6], [2, 3], [5], [7]], [[0, 4], [1], [6], [2], [3, 5], [7]], [[0], [4], [1, 6], [2], [3, 5], [7]], [[0], [4], [1], [6], [2, 3, 5], [7]], [[0, 4], [1, 6], [2, 3, 5], [7]], [[0, 4], [1, 6], [2, 3], [5, 7]], [[0, 4], [1, 6], [2], [3, 5, 7]], [[0, 4], [1], [6], [2, 3, 5, 7]], [[0], [4], [1, 6], [2, 3, 5, 7]], [[0, 4], [1, 6], [2, 3, 5, 7]]] :=
  of_decide_eq_true checkedBatch1660.2.2.2.1

theorem checked1664 : fastSearch 7 10 [0, 4, 6, 2, 1, 5, 3, 7] = out1664 :=
  of_decide_eq_true checkedBatch1660.2.2.2.2

def out1665 : List Schedule := []

def out1667 : List Schedule := []

def out1668 : List Schedule := []

def out1669 : List Schedule := []

private theorem checkedBatch1665 :
    (decide (fastSearch 7 10 [0, 4, 6, 2, 1, 5, 7, 3] = out1665) = true) ∧
    (decide (fastNext 7 [0, 4, 1, 2, 6, 5, 3, 7] = [[[0, 4], [1, 2], [6], [5], [3], [7]],
      [[0, 4], [1], [2, 6], [5], [3], [7]],
      [[0], [4], [1, 2, 6], [5], [3], [7]],
      [[0], [4], [1, 2, 6], [5], [3, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 0, 6, 2, 5, 3, 7] = out1667) = true) ∧
    (decide (fastSearch 7 10 [0, 6, 4, 1, 2, 5, 3, 7] = out1668) = true) ∧
    (decide (fastSearch 7 10 [1, 0, 4, 6, 5, 2, 3, 7] = out1669) = true) := by decide +kernel

theorem checked1665 : fastSearch 7 10 [0, 4, 6, 2, 1, 5, 7, 3] = out1665 :=
  of_decide_eq_true checkedBatch1665.1

theorem next1666 : fastNext 7 [0, 4, 1, 2, 6, 5, 3, 7] = [[[0, 4], [1, 2], [6], [5], [3], [7]], [[0, 4], [1], [2, 6], [5], [3], [7]], [[0], [4], [1, 2, 6], [5], [3], [7]], [[0], [4], [1, 2, 6], [5], [3, 7]]] :=
  of_decide_eq_true checkedBatch1665.2.1

theorem checked1667 : fastSearch 7 10 [4, 1, 0, 6, 2, 5, 3, 7] = out1667 :=
  of_decide_eq_true checkedBatch1665.2.2.1

theorem checked1668 : fastSearch 7 10 [0, 6, 4, 1, 2, 5, 3, 7] = out1668 :=
  of_decide_eq_true checkedBatch1665.2.2.2.1

theorem checked1669 : fastSearch 7 10 [1, 0, 4, 6, 5, 2, 3, 7] = out1669 :=
  of_decide_eq_true checkedBatch1665.2.2.2.2

def out1670 : List Schedule := []

def out1671 : List Schedule := []

def out1672 : List Schedule := []

def out1673 : List Schedule := []

def out1674 : List Schedule := []

private theorem checkedBatch1670 :
    (decide (fastSearch 7 10 [0, 4, 1, 6, 5, 2, 3, 7] = out1670) = true) ∧
    (decide (fastSearch 7 10 [0, 1, 6, 4, 5, 2, 3, 7] = out1671) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 0, 6, 2, 5, 7, 3] = out1672) = true) ∧
    (decide (fastSearch 7 10 [0, 6, 4, 1, 2, 5, 7, 3] = out1673) = true) ∧
    (decide (fastSearch 7 10 [6, 4, 1, 0, 2, 5, 7, 3] = out1674) = true) := by decide +kernel

theorem checked1670 : fastSearch 7 10 [0, 4, 1, 6, 5, 2, 3, 7] = out1670 :=
  of_decide_eq_true checkedBatch1670.1

theorem checked1671 : fastSearch 7 10 [0, 1, 6, 4, 5, 2, 3, 7] = out1671 :=
  of_decide_eq_true checkedBatch1670.2.1

theorem checked1672 : fastSearch 7 10 [4, 1, 0, 6, 2, 5, 7, 3] = out1672 :=
  of_decide_eq_true checkedBatch1670.2.2.1

theorem checked1673 : fastSearch 7 10 [0, 6, 4, 1, 2, 5, 7, 3] = out1673 :=
  of_decide_eq_true checkedBatch1670.2.2.2.1

theorem checked1674 : fastSearch 7 10 [6, 4, 1, 0, 2, 5, 7, 3] = out1674 :=
  of_decide_eq_true checkedBatch1670.2.2.2.2

def out1675 : List Schedule := []

def out1676 : List Schedule := []

def out1678 : List Schedule := []

def out1679 : List Schedule := []

private theorem checkedBatch1675 :
    (decide (fastSearch 7 10 [1, 0, 6, 4, 5, 2, 7, 3] = out1675) = true) ∧
    (decide (fastSearch 7 10 [6, 4, 1, 0, 5, 2, 7, 3] = out1676) = true) ∧
    (decide (fastNext 7 [0, 1, 4, 6, 2, 5, 3, 7] = [[[0, 1, 4], [6], [2], [5], [3], [7]],
      [[0, 1], [4, 6], [2], [5], [3], [7]],
      [[0], [1, 4, 6], [2], [5], [3], [7]],
      [[0, 1], [4], [6], [2, 5], [3], [7]],
      [[0], [1, 4], [6], [2, 5], [3], [7]],
      [[0], [1], [4, 6], [2, 5], [3], [7]],
      [[0, 1, 4], [6], [2], [5], [3, 7]],
      [[0], [1, 4, 6], [2], [5], [3, 7]],
      [[0, 1, 4, 6], [2], [5], [3, 7]],
      [[0, 1], [4, 6], [2, 5], [3, 7]],
      [[0, 1, 4, 6], [2, 5], [3, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [4, 1, 0, 6, 2, 5, 3, 7] = out1678) = true) ∧
    (decide (fastSearch 7 11 [4, 1, 0, 2, 6, 3, 7, 5] = out1679) = true) := by decide +kernel

theorem checked1675 : fastSearch 7 10 [1, 0, 6, 4, 5, 2, 7, 3] = out1675 :=
  of_decide_eq_true checkedBatch1675.1

theorem checked1676 : fastSearch 7 10 [6, 4, 1, 0, 5, 2, 7, 3] = out1676 :=
  of_decide_eq_true checkedBatch1675.2.1

theorem next1677 : fastNext 7 [0, 1, 4, 6, 2, 5, 3, 7] = [[[0, 1, 4], [6], [2], [5], [3], [7]], [[0, 1], [4, 6], [2], [5], [3], [7]], [[0], [1, 4, 6], [2], [5], [3], [7]], [[0, 1], [4], [6], [2, 5], [3], [7]], [[0], [1, 4], [6], [2, 5], [3], [7]], [[0], [1], [4, 6], [2, 5], [3], [7]], [[0, 1, 4], [6], [2], [5], [3, 7]], [[0], [1, 4, 6], [2], [5], [3, 7]], [[0, 1, 4, 6], [2], [5], [3, 7]], [[0, 1], [4, 6], [2, 5], [3, 7]], [[0, 1, 4, 6], [2, 5], [3, 7]]] :=
  of_decide_eq_true checkedBatch1675.2.2.1

theorem checked1678 : fastSearch 7 11 [4, 1, 0, 6, 2, 5, 3, 7] = out1678 :=
  of_decide_eq_true checkedBatch1675.2.2.2.1

theorem checked1679 : fastSearch 7 11 [4, 1, 0, 2, 6, 3, 7, 5] = out1679 :=
  of_decide_eq_true checkedBatch1675.2.2.2.2

end MarkedDeterminantCoverage7
