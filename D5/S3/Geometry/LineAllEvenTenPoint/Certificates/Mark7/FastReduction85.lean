/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction85
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction85.checked1700
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1700 : List Schedule := []

def out1701 : List Schedule := []

def out1702 : List Schedule := []

def out1703 : List Schedule := []

def out1704 : List Schedule := []

private theorem checkedBatch1700 :
    (decide (fastSearch 7 11 [4, 1, 0, 3, 6, 5, 2, 7] = out1700) = true) ∧
    (decide (fastSearch 7 11 [1, 4, 3, 0, 6, 5, 2, 7] = out1701) = true) ∧
    (decide (fastSearch 7 11 [1, 4, 0, 6, 3, 5, 2, 7] = out1702) = true) ∧
    (decide (fastSearch 7 11 [4, 1, 6, 3, 0, 5, 2, 7] = out1703) = true) ∧
    (decide (fastSearch 7 11 [1, 4, 6, 3, 0, 2, 7, 5] = out1704) = true) := by decide +kernel

theorem checked1700 : fastSearch 7 11 [4, 1, 0, 3, 6, 5, 2, 7] = out1700 :=
  of_decide_eq_true checkedBatch1700.1

theorem checked1701 : fastSearch 7 11 [1, 4, 3, 0, 6, 5, 2, 7] = out1701 :=
  of_decide_eq_true checkedBatch1700.2.1

theorem checked1702 : fastSearch 7 11 [1, 4, 0, 6, 3, 5, 2, 7] = out1702 :=
  of_decide_eq_true checkedBatch1700.2.2.1

theorem checked1703 : fastSearch 7 11 [4, 1, 6, 3, 0, 5, 2, 7] = out1703 :=
  of_decide_eq_true checkedBatch1700.2.2.2.1

theorem checked1704 : fastSearch 7 11 [1, 4, 6, 3, 0, 2, 7, 5] = out1704 :=
  of_decide_eq_true checkedBatch1700.2.2.2.2

def out1705 : List Schedule := []

def out1706 : List Schedule := []

def out1707 : List Schedule := []

def out1708 : List Schedule := []

private theorem checkedBatch1705 :
    (decide (fastSearch 7 11 [4, 1, 3, 0, 6, 7, 5, 2] = out1705) = true) ∧
    (decide (fastSearch 7 11 [4, 1, 0, 6, 3, 7, 5, 2] = out1706) = true) ∧
    (decide (fastSearch 7 11 [1, 4, 6, 3, 0, 7, 5, 2] = out1707) = true) ∧
    (decide (fastSearch 7 11 [4, 1, 6, 3, 0, 7, 5, 2] = out1708) = true) ∧
    (decide (fastNext 7 [1, 4, 0, 3, 6, 2, 5, 7] = [[[1, 4], [0, 3], [6], [2], [5], [7]],
      [[1, 4], [0], [3, 6], [2], [5], [7]],
      [[1], [4], [0, 3, 6], [2], [5], [7]],
      [[1, 4], [0], [3], [6], [2, 5], [7]],
      [[1], [4], [0, 3], [6], [2, 5], [7]],
      [[1], [4], [0], [3, 6], [2, 5], [7]],
      [[1, 4], [0, 3, 6], [2, 5], [7]],
      [[1], [4], [0, 3, 6], [2], [5, 7]],
      [[1, 4], [0, 3], [6], [2, 5, 7]],
      [[1, 4], [0], [3, 6], [2, 5, 7]],
      [[1], [4], [0, 3, 6], [2, 5, 7]],
      [[1, 4], [0, 3, 6], [2, 5, 7]]]) = true) := by decide +kernel

theorem checked1705 : fastSearch 7 11 [4, 1, 3, 0, 6, 7, 5, 2] = out1705 :=
  of_decide_eq_true checkedBatch1705.1

theorem checked1706 : fastSearch 7 11 [4, 1, 0, 6, 3, 7, 5, 2] = out1706 :=
  of_decide_eq_true checkedBatch1705.2.1

theorem checked1707 : fastSearch 7 11 [1, 4, 6, 3, 0, 7, 5, 2] = out1707 :=
  of_decide_eq_true checkedBatch1705.2.2.1

theorem checked1708 : fastSearch 7 11 [4, 1, 6, 3, 0, 7, 5, 2] = out1708 :=
  of_decide_eq_true checkedBatch1705.2.2.2.1

theorem next1709 : fastNext 7 [1, 4, 0, 3, 6, 2, 5, 7] = [[[1, 4], [0, 3], [6], [2], [5], [7]], [[1, 4], [0], [3, 6], [2], [5], [7]], [[1], [4], [0, 3, 6], [2], [5], [7]], [[1, 4], [0], [3], [6], [2, 5], [7]], [[1], [4], [0, 3], [6], [2, 5], [7]], [[1], [4], [0], [3, 6], [2, 5], [7]], [[1, 4], [0, 3, 6], [2, 5], [7]], [[1], [4], [0, 3, 6], [2], [5, 7]], [[1, 4], [0, 3], [6], [2, 5, 7]], [[1, 4], [0], [3, 6], [2, 5, 7]], [[1], [4], [0, 3, 6], [2, 5, 7]], [[1, 4], [0, 3, 6], [2, 5, 7]]] :=
  of_decide_eq_true checkedBatch1705.2.2.2.2

def out1711 : List Schedule := []

def out1712 : List Schedule := []

def out1713 : List Schedule := []

private theorem checkedBatch1710 :
    (decide (fastNext 7 [1, 0, 4, 3, 2, 6, 5, 7] = [[[1], [0, 4], [3], [2, 6], [5], [7]]]) = true) ∧
    (decide (fastSearch 7 11 [1, 6, 2, 0, 3, 5, 4, 7] = out1711) = true) ∧
    (decide (fastSearch 7 11 [1, 0, 6, 2, 5, 3, 4, 7] = out1712) = true) ∧
    (decide (fastSearch 7 11 [1, 6, 2, 0, 3, 5, 7, 4] = out1713) = true) ∧
    (decide (fastNext 7 [1, 0, 2, 6, 3, 5, 4, 7] = [[[1], [0, 2, 6], [3], [5], [4], [7]],
      [[1], [0, 2], [6], [3, 5], [4], [7]],
      [[1], [0], [2, 6], [3, 5], [4], [7]],
      [[1], [0, 2, 6], [3], [5], [4, 7]]]) = true) := by decide +kernel

theorem next1710 : fastNext 7 [1, 0, 4, 3, 2, 6, 5, 7] = [[[1], [0, 4], [3], [2, 6], [5], [7]]] :=
  of_decide_eq_true checkedBatch1710.1

theorem checked1711 : fastSearch 7 11 [1, 6, 2, 0, 3, 5, 4, 7] = out1711 :=
  of_decide_eq_true checkedBatch1710.2.1

theorem checked1712 : fastSearch 7 11 [1, 0, 6, 2, 5, 3, 4, 7] = out1712 :=
  of_decide_eq_true checkedBatch1710.2.2.1

theorem checked1713 : fastSearch 7 11 [1, 6, 2, 0, 3, 5, 7, 4] = out1713 :=
  of_decide_eq_true checkedBatch1710.2.2.2.1

theorem next1714 : fastNext 7 [1, 0, 2, 6, 3, 5, 4, 7] = [[[1], [0, 2, 6], [3], [5], [4], [7]], [[1], [0, 2], [6], [3, 5], [4], [7]], [[1], [0], [2, 6], [3, 5], [4], [7]], [[1], [0, 2, 6], [3], [5], [4, 7]]] :=
  of_decide_eq_true checkedBatch1710.2.2.2.2

def out1715 : List Schedule := []

def out1716 : List Schedule := []

def out1717 : List Schedule := []

def out1718 : List Schedule := []

def out1719 : List Schedule := []

private theorem checkedBatch1715 :
    (decide (fastSearch 7 11 [2, 0, 6, 1, 3, 5, 4, 7] = out1715) = true) ∧
    (decide (fastSearch 7 10 [6, 2, 0, 1, 5, 3, 4, 7] = out1716) = true) ∧
    (decide (fastSearch 7 10 [0, 6, 2, 5, 1, 3, 4, 7] = out1717) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 6, 1, 5, 4, 3, 7] = out1718) = true) ∧
    (decide (fastSearch 7 10 [0, 6, 2, 1, 5, 4, 3, 7] = out1719) = true) := by decide +kernel

theorem checked1715 : fastSearch 7 11 [2, 0, 6, 1, 3, 5, 4, 7] = out1715 :=
  of_decide_eq_true checkedBatch1715.1

theorem checked1716 : fastSearch 7 10 [6, 2, 0, 1, 5, 3, 4, 7] = out1716 :=
  of_decide_eq_true checkedBatch1715.2.1

theorem checked1717 : fastSearch 7 10 [0, 6, 2, 5, 1, 3, 4, 7] = out1717 :=
  of_decide_eq_true checkedBatch1715.2.2.1

theorem checked1718 : fastSearch 7 10 [2, 0, 6, 1, 5, 4, 3, 7] = out1718 :=
  of_decide_eq_true checkedBatch1715.2.2.2.1

theorem checked1719 : fastSearch 7 10 [0, 6, 2, 1, 5, 4, 3, 7] = out1719 :=
  of_decide_eq_true checkedBatch1715.2.2.2.2

end MarkedDeterminantCoverage7
