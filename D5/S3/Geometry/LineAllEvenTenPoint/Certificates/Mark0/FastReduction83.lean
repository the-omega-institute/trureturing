/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction83
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction83.checked1660
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1660 : List Schedule := []

def out1661 : List Schedule := []

def out1662 : List Schedule := []

def out1663 : List Schedule := []

def out1664 : List Schedule := []

private theorem checkedBatch1660 :
    (decide (fastSearch 0 10 [0, 1, 5, 7, 2, 4, 3, 6] = out1660) = true) ∧
    (decide (fastSearch 0 10 [5, 1, 0, 7, 2, 4, 3, 6] = out1661) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 1, 2, 7, 3, 6, 4] = out1662) = true) ∧
    (decide (fastSearch 0 9 [0, 7, 5, 1, 2, 3, 6, 4] = out1663) = true) ∧
    (decide (fastSearch 0 9 [0, 1, 7, 5, 3, 2, 6, 4] = out1664) = true) := by decide +kernel

theorem checked1660 : fastSearch 0 10 [0, 1, 5, 7, 2, 4, 3, 6] = out1660 :=
  of_decide_eq_true checkedBatch1660.1

theorem checked1661 : fastSearch 0 10 [5, 1, 0, 7, 2, 4, 3, 6] = out1661 :=
  of_decide_eq_true checkedBatch1660.2.1

theorem checked1662 : fastSearch 0 10 [0, 5, 1, 2, 7, 3, 6, 4] = out1662 :=
  of_decide_eq_true checkedBatch1660.2.2.1

theorem checked1663 : fastSearch 0 9 [0, 7, 5, 1, 2, 3, 6, 4] = out1663 :=
  of_decide_eq_true checkedBatch1660.2.2.2.1

theorem checked1664 : fastSearch 0 9 [0, 1, 7, 5, 3, 2, 6, 4] = out1664 :=
  of_decide_eq_true checkedBatch1660.2.2.2.2

def out1665 : List Schedule := []

def out1666 : List Schedule := []

def out1667 : List Schedule := []

def out1668 : List Schedule := []

def out1669 : List Schedule := []

private theorem checkedBatch1665 :
    (decide (fastSearch 0 9 [7, 5, 1, 0, 3, 2, 6, 4] = out1665) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 1, 7, 2, 6, 3, 4] = out1666) = true) ∧
    (decide (fastSearch 0 9 [0, 1, 7, 5, 2, 6, 3, 4] = out1667) = true) ∧
    (decide (fastSearch 0 9 [7, 5, 1, 0, 2, 6, 3, 4] = out1668) = true) ∧
    (decide (fastSearch 0 9 [0, 1, 5, 7, 6, 3, 2, 4] = out1669) = true) := by decide +kernel

theorem checked1665 : fastSearch 0 9 [7, 5, 1, 0, 3, 2, 6, 4] = out1665 :=
  of_decide_eq_true checkedBatch1665.1

theorem checked1666 : fastSearch 0 9 [0, 5, 1, 7, 2, 6, 3, 4] = out1666 :=
  of_decide_eq_true checkedBatch1665.2.1

theorem checked1667 : fastSearch 0 9 [0, 1, 7, 5, 2, 6, 3, 4] = out1667 :=
  of_decide_eq_true checkedBatch1665.2.2.1

theorem checked1668 : fastSearch 0 9 [7, 5, 1, 0, 2, 6, 3, 4] = out1668 :=
  of_decide_eq_true checkedBatch1665.2.2.2.1

theorem checked1669 : fastSearch 0 9 [0, 1, 5, 7, 6, 3, 2, 4] = out1669 :=
  of_decide_eq_true checkedBatch1665.2.2.2.2

def out1670 : List Schedule := []

def out1671 : List Schedule := []

def out1672 : List Schedule := []

def out1673 : List Schedule := []

private theorem checkedBatch1670 :
    (decide (fastSearch 0 9 [1, 0, 5, 7, 6, 3, 2, 4] = out1670) = true) ∧
    (decide (fastSearch 0 9 [5, 1, 0, 7, 6, 3, 2, 4] = out1671) = true) ∧
    (decide (fastSearch 0 9 [0, 7, 5, 1, 6, 3, 2, 4] = out1672) = true) ∧
    (decide (fastSearch 0 9 [7, 5, 1, 0, 6, 3, 2, 4] = out1673) = true) ∧
    (decide (fastNext 0 [0, 1, 5, 7, 2, 3, 6, 4] = [[[0], [1, 5, 7], [2], [3], [6], [4]],
      [[0], [1, 5], [7], [2, 3], [6], [4]],
      [[0], [1], [5, 7], [2, 3], [6], [4]],
      [[0, 1, 5, 7], [2, 3], [6], [4]],
      [[0], [1, 5], [7], [2], [3, 6], [4]],
      [[0], [1], [5, 7], [2], [3, 6], [4]],
      [[0, 1, 5, 7], [2], [3, 6], [4]],
      [[0], [1], [5], [7], [2, 3, 6], [4]],
      [[0, 1], [5], [7], [2, 3, 6], [4]],
      [[0, 1, 5], [7], [2, 3, 6], [4]],
      [[0], [1, 5, 7], [2, 3, 6], [4]],
      [[0, 1, 5, 7], [2, 3, 6], [4]]]) = true) := by decide +kernel

theorem checked1670 : fastSearch 0 9 [1, 0, 5, 7, 6, 3, 2, 4] = out1670 :=
  of_decide_eq_true checkedBatch1670.1

theorem checked1671 : fastSearch 0 9 [5, 1, 0, 7, 6, 3, 2, 4] = out1671 :=
  of_decide_eq_true checkedBatch1670.2.1

theorem checked1672 : fastSearch 0 9 [0, 7, 5, 1, 6, 3, 2, 4] = out1672 :=
  of_decide_eq_true checkedBatch1670.2.2.1

theorem checked1673 : fastSearch 0 9 [7, 5, 1, 0, 6, 3, 2, 4] = out1673 :=
  of_decide_eq_true checkedBatch1670.2.2.2.1

theorem next1674 : fastNext 0 [0, 1, 5, 7, 2, 3, 6, 4] = [[[0], [1, 5, 7], [2], [3], [6], [4]], [[0], [1, 5], [7], [2, 3], [6], [4]], [[0], [1], [5, 7], [2, 3], [6], [4]], [[0, 1, 5, 7], [2, 3], [6], [4]], [[0], [1, 5], [7], [2], [3, 6], [4]], [[0], [1], [5, 7], [2], [3, 6], [4]], [[0, 1, 5, 7], [2], [3, 6], [4]], [[0], [1], [5], [7], [2, 3, 6], [4]], [[0, 1], [5], [7], [2, 3, 6], [4]], [[0, 1, 5], [7], [2, 3, 6], [4]], [[0], [1, 5, 7], [2, 3, 6], [4]], [[0, 1, 5, 7], [2, 3, 6], [4]]] :=
  of_decide_eq_true checkedBatch1670.2.2.2.2

def out1675 : List Schedule := []

def out1676 : List Schedule := []

def out1677 : List Schedule := []

def out1678 : List Schedule := []

def out1679 : List Schedule := []

private theorem checkedBatch1675 :
    (decide (fastSearch 0 10 [5, 1, 0, 7, 2, 3, 6, 4] = out1675) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 5, 2, 7, 6, 4, 3] = out1676) = true) ∧
    (decide (fastSearch 0 10 [1, 0, 5, 2, 7, 6, 4, 3] = out1677) = true) ∧
    (decide (fastSearch 0 10 [5, 1, 0, 2, 7, 6, 4, 3] = out1678) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 1, 7, 2, 6, 4, 3] = out1679) = true) := by decide +kernel

theorem checked1675 : fastSearch 0 10 [5, 1, 0, 7, 2, 3, 6, 4] = out1675 :=
  of_decide_eq_true checkedBatch1675.1

theorem checked1676 : fastSearch 0 10 [0, 1, 5, 2, 7, 6, 4, 3] = out1676 :=
  of_decide_eq_true checkedBatch1675.2.1

theorem checked1677 : fastSearch 0 10 [1, 0, 5, 2, 7, 6, 4, 3] = out1677 :=
  of_decide_eq_true checkedBatch1675.2.2.1

theorem checked1678 : fastSearch 0 10 [5, 1, 0, 2, 7, 6, 4, 3] = out1678 :=
  of_decide_eq_true checkedBatch1675.2.2.2.1

theorem checked1679 : fastSearch 0 10 [0, 5, 1, 7, 2, 6, 4, 3] = out1679 :=
  of_decide_eq_true checkedBatch1675.2.2.2.2

end MarkedDeterminantCoverage0
