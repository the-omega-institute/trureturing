/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction87
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction87.checked1740
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1740 : List Schedule := []

def out1742 : List Schedule := []

def out1743 : List Schedule := []

def out1744 : List Schedule := []

private theorem checkedBatch1740 :
    (decide (fastSearch 7 12 [6, 3, 2, 1, 0, 5, 7, 4] = out1740) = true) ∧
    (decide (fastNext 7 [0, 1, 2, 3, 6, 5, 4, 7] = [[[0, 1, 2], [3], [6], [5], [4], [7]],
      [[0, 1], [2, 3], [6], [5], [4], [7]],
      [[0], [1, 2, 3], [6], [5], [4], [7]],
      [[0, 1], [2], [3, 6], [5], [4], [7]],
      [[0], [1, 2], [3, 6], [5], [4], [7]],
      [[0], [1], [2, 3, 6], [5], [4], [7]],
      [[0, 1, 2, 3, 6], [5], [4], [7]],
      [[0, 1, 2], [3], [6], [5], [4, 7]],
      [[0], [1, 2, 3], [6], [5], [4, 7]],
      [[0, 1, 2, 3], [6], [5], [4, 7]],
      [[0], [1], [2, 3, 6], [5], [4, 7]],
      [[0], [1, 2, 3, 6], [5], [4, 7]],
      [[0, 1, 2, 3, 6], [5], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 13 [2, 1, 0, 3, 6, 5, 4, 7] = out1742) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 6, 0, 2, 5, 4, 7] = out1743) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 0, 6, 5, 2, 4, 7] = out1744) = true) := by decide +kernel

theorem checked1740 : fastSearch 7 12 [6, 3, 2, 1, 0, 5, 7, 4] = out1740 :=
  of_decide_eq_true checkedBatch1740.1

theorem next1741 : fastNext 7 [0, 1, 2, 3, 6, 5, 4, 7] = [[[0, 1, 2], [3], [6], [5], [4], [7]], [[0, 1], [2, 3], [6], [5], [4], [7]], [[0], [1, 2, 3], [6], [5], [4], [7]], [[0, 1], [2], [3, 6], [5], [4], [7]], [[0], [1, 2], [3, 6], [5], [4], [7]], [[0], [1], [2, 3, 6], [5], [4], [7]], [[0, 1, 2, 3, 6], [5], [4], [7]], [[0, 1, 2], [3], [6], [5], [4, 7]], [[0], [1, 2, 3], [6], [5], [4, 7]], [[0, 1, 2, 3], [6], [5], [4, 7]], [[0], [1], [2, 3, 6], [5], [4, 7]], [[0], [1, 2, 3, 6], [5], [4, 7]], [[0, 1, 2, 3, 6], [5], [4, 7]]] :=
  of_decide_eq_true checkedBatch1740.2.1

theorem checked1742 : fastSearch 7 13 [2, 1, 0, 3, 6, 5, 4, 7] = out1742 :=
  of_decide_eq_true checkedBatch1740.2.2.1

theorem checked1743 : fastSearch 7 11 [3, 1, 6, 0, 2, 5, 4, 7] = out1743 :=
  of_decide_eq_true checkedBatch1740.2.2.2.1

theorem checked1744 : fastSearch 7 11 [3, 1, 0, 6, 5, 2, 4, 7] = out1744 :=
  of_decide_eq_true checkedBatch1740.2.2.2.2

def out1745 : List Schedule := []

def out1746 : List Schedule := []

def out1749 : List Schedule := []

private theorem checkedBatch1745 :
    (decide (fastSearch 7 11 [1, 3, 6, 0, 5, 2, 4, 7] = out1745) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 6, 0, 5, 2, 7, 4] = out1746) = true) ∧
    (decide (fastNext 7 [1, 3, 0, 6, 2, 5, 4, 7] = [[[1, 3], [0, 6], [2], [5], [4], [7]],
      [[1, 3], [0], [6], [2, 5], [4], [7]],
      [[1], [3], [0, 6], [2, 5], [4], [7]],
      [[1, 3], [0, 6], [2, 5], [4, 7]]]) = true) ∧
    (decide (fastNext 7 [1, 0, 3, 2, 6, 5, 4, 7] = [[[1], [0, 3], [2, 6], [5], [4], [7]]]) = true) ∧
    (decide (fastSearch 7 13 [0, 3, 2, 1, 6, 5, 4, 7] = out1749) = true) := by decide +kernel

theorem checked1745 : fastSearch 7 11 [1, 3, 6, 0, 5, 2, 4, 7] = out1745 :=
  of_decide_eq_true checkedBatch1745.1

theorem checked1746 : fastSearch 7 11 [3, 1, 6, 0, 5, 2, 7, 4] = out1746 :=
  of_decide_eq_true checkedBatch1745.2.1

theorem next1747 : fastNext 7 [1, 3, 0, 6, 2, 5, 4, 7] = [[[1, 3], [0, 6], [2], [5], [4], [7]], [[1, 3], [0], [6], [2, 5], [4], [7]], [[1], [3], [0, 6], [2, 5], [4], [7]], [[1, 3], [0, 6], [2, 5], [4, 7]]] :=
  of_decide_eq_true checkedBatch1745.2.2.1

theorem next1748 : fastNext 7 [1, 0, 3, 2, 6, 5, 4, 7] = [[[1], [0, 3], [2, 6], [5], [4], [7]]] :=
  of_decide_eq_true checkedBatch1745.2.2.2.1

theorem checked1749 : fastSearch 7 13 [0, 3, 2, 1, 6, 5, 4, 7] = out1749 :=
  of_decide_eq_true checkedBatch1745.2.2.2.2

def out1750 : List Schedule := []

def out1751 : List Schedule := []

def out1752 : List Schedule := []

def out1753 : List Schedule := []

def out1754 : List Schedule := []

private theorem checkedBatch1750 :
    (decide (fastSearch 7 13 [3, 2, 1, 0, 6, 5, 4, 7] = out1750) = true) ∧
    (decide (fastSearch 7 13 [2, 1, 0, 6, 5, 4, 3, 7] = out1751) = true) ∧
    (decide (fastSearch 7 13 [0, 1, 6, 5, 4, 3, 2, 7] = out1752) = true) ∧
    (decide (fastSearch 7 13 [0, 6, 5, 4, 3, 2, 1, 7] = out1753) = true) ∧
    (decide (fastSearch 7 13 [6, 5, 4, 3, 2, 1, 0, 7] = out1754) = true) := by decide +kernel

theorem checked1750 : fastSearch 7 13 [3, 2, 1, 0, 6, 5, 4, 7] = out1750 :=
  of_decide_eq_true checkedBatch1750.1

theorem checked1751 : fastSearch 7 13 [2, 1, 0, 6, 5, 4, 3, 7] = out1751 :=
  of_decide_eq_true checkedBatch1750.2.1

theorem checked1752 : fastSearch 7 13 [0, 1, 6, 5, 4, 3, 2, 7] = out1752 :=
  of_decide_eq_true checkedBatch1750.2.2.1

theorem checked1753 : fastSearch 7 13 [0, 6, 5, 4, 3, 2, 1, 7] = out1753 :=
  of_decide_eq_true checkedBatch1750.2.2.2.1

theorem checked1754 : fastSearch 7 13 [6, 5, 4, 3, 2, 1, 0, 7] = out1754 :=
  of_decide_eq_true checkedBatch1750.2.2.2.2

def out1755 : List Schedule := []

def out1756 : List Schedule := []

def out1757 : List Schedule := []

def out1758 : List Schedule := []

def out1759 : List Schedule := []

private theorem checkedBatch1755 :
    (decide (fastSearch 7 13 [2, 1, 0, 3, 4, 5, 7, 6] = out1755) = true) ∧
    (decide (fastSearch 7 13 [0, 3, 2, 1, 4, 5, 7, 6] = out1756) = true) ∧
    (decide (fastSearch 7 13 [3, 2, 1, 0, 4, 5, 7, 6] = out1757) = true) ∧
    (decide (fastSearch 7 13 [0, 1, 4, 3, 2, 5, 7, 6] = out1758) = true) ∧
    (decide (fastSearch 7 13 [0, 4, 3, 2, 1, 5, 7, 6] = out1759) = true) := by decide +kernel

theorem checked1755 : fastSearch 7 13 [2, 1, 0, 3, 4, 5, 7, 6] = out1755 :=
  of_decide_eq_true checkedBatch1755.1

theorem checked1756 : fastSearch 7 13 [0, 3, 2, 1, 4, 5, 7, 6] = out1756 :=
  of_decide_eq_true checkedBatch1755.2.1

theorem checked1757 : fastSearch 7 13 [3, 2, 1, 0, 4, 5, 7, 6] = out1757 :=
  of_decide_eq_true checkedBatch1755.2.2.1

theorem checked1758 : fastSearch 7 13 [0, 1, 4, 3, 2, 5, 7, 6] = out1758 :=
  of_decide_eq_true checkedBatch1755.2.2.2.1

theorem checked1759 : fastSearch 7 13 [0, 4, 3, 2, 1, 5, 7, 6] = out1759 :=
  of_decide_eq_true checkedBatch1755.2.2.2.2

end MarkedDeterminantCoverage7
