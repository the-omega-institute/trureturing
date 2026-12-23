/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction85
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction85.checked1700
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1700 : List Schedule := []

def out1701 : List Schedule := []

def out1702 : List Schedule := []

def out1704 : List Schedule := []

private theorem checkedBatch1700 :
    (decide (fastSearch 0 11 [1, 0, 5, 2, 7, 3, 6, 4] = out1700) = true) ∧
    (decide (fastSearch 0 11 [0, 5, 2, 1, 7, 3, 6, 4] = out1701) = true) ∧
    (decide (fastSearch 0 11 [5, 2, 1, 0, 7, 3, 6, 4] = out1702) = true) ∧
    (decide (fastNext 0 [0, 1, 2, 5, 3, 7, 4, 6] = [[[0], [1, 2, 5], [3], [7], [4], [6]],
      [[0], [1, 2], [5], [3, 7], [4], [6]],
      [[0], [1], [2, 5], [3, 7], [4], [6]],
      [[0, 1, 2, 5], [3, 7], [4], [6]],
      [[0], [1, 2], [5], [3], [7], [4, 6]],
      [[0], [1], [2, 5], [3], [7], [4, 6]],
      [[0, 1, 2, 5], [3], [7], [4, 6]],
      [[0], [1], [2], [5], [3, 7], [4, 6]],
      [[0, 1, 2], [5], [3, 7], [4, 6]],
      [[0, 1], [2, 5], [3, 7], [4, 6]],
      [[0], [1, 2, 5], [3, 7], [4, 6]],
      [[0, 1, 2, 5], [3, 7], [4, 6]]]) = true) ∧
    (decide (fastSearch 0 12 [2, 1, 0, 5, 3, 7, 4, 6] = out1704) = true) := by decide +kernel

theorem checked1700 : fastSearch 0 11 [1, 0, 5, 2, 7, 3, 6, 4] = out1700 :=
  of_decide_eq_true checkedBatch1700.1

theorem checked1701 : fastSearch 0 11 [0, 5, 2, 1, 7, 3, 6, 4] = out1701 :=
  of_decide_eq_true checkedBatch1700.2.1

theorem checked1702 : fastSearch 0 11 [5, 2, 1, 0, 7, 3, 6, 4] = out1702 :=
  of_decide_eq_true checkedBatch1700.2.2.1

theorem next1703 : fastNext 0 [0, 1, 2, 5, 3, 7, 4, 6] = [[[0], [1, 2, 5], [3], [7], [4], [6]], [[0], [1, 2], [5], [3, 7], [4], [6]], [[0], [1], [2, 5], [3, 7], [4], [6]], [[0, 1, 2, 5], [3, 7], [4], [6]], [[0], [1, 2], [5], [3], [7], [4, 6]], [[0], [1], [2, 5], [3], [7], [4, 6]], [[0, 1, 2, 5], [3], [7], [4, 6]], [[0], [1], [2], [5], [3, 7], [4, 6]], [[0, 1, 2], [5], [3, 7], [4, 6]], [[0, 1], [2, 5], [3, 7], [4, 6]], [[0], [1, 2, 5], [3, 7], [4, 6]], [[0, 1, 2, 5], [3, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch1700.2.2.2.1

theorem checked1704 : fastSearch 0 12 [2, 1, 0, 5, 3, 7, 4, 6] = out1704 :=
  of_decide_eq_true checkedBatch1700.2.2.2.2

def out1705 : List Schedule := []

def out1707 : List Schedule := []

def out1708 : List Schedule := []

def out1709 : List Schedule := []

private theorem checkedBatch1705 :
    (decide (fastSearch 0 12 [5, 3, 2, 1, 0, 7, 4, 6] = out1705) = true) ∧
    (decide (fastNext 0 [0, 1, 2, 3, 5, 4, 7, 6] = [[[0], [1, 2, 3], [5], [4], [7], [6]],
      [[0], [1, 2], [3, 5], [4], [7], [6]],
      [[0], [1], [2, 3, 5], [4], [7], [6]],
      [[0, 1], [2, 3, 5], [4], [7], [6]],
      [[0, 1, 2, 3, 5], [4], [7], [6]],
      [[0], [1, 2], [3], [5], [4, 7], [6]],
      [[0], [1], [2, 3], [5], [4, 7], [6]],
      [[0, 1, 2, 3], [5], [4, 7], [6]],
      [[0], [1], [2], [3, 5], [4, 7], [6]],
      [[0, 1, 2], [3, 5], [4, 7], [6]],
      [[0, 1, 2, 3, 5], [4, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 13 [2, 1, 0, 3, 5, 4, 7, 6] = out1707) = true) ∧
    (decide (fastSearch 0 13 [1, 0, 3, 2, 5, 4, 7, 6] = out1708) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 5, 2, 7, 1, 4, 6] = out1709) = true) := by decide +kernel

theorem checked1705 : fastSearch 0 12 [5, 3, 2, 1, 0, 7, 4, 6] = out1705 :=
  of_decide_eq_true checkedBatch1705.1

theorem next1706 : fastNext 0 [0, 1, 2, 3, 5, 4, 7, 6] = [[[0], [1, 2, 3], [5], [4], [7], [6]], [[0], [1, 2], [3, 5], [4], [7], [6]], [[0], [1], [2, 3, 5], [4], [7], [6]], [[0, 1], [2, 3, 5], [4], [7], [6]], [[0, 1, 2, 3, 5], [4], [7], [6]], [[0], [1, 2], [3], [5], [4, 7], [6]], [[0], [1], [2, 3], [5], [4, 7], [6]], [[0, 1, 2, 3], [5], [4, 7], [6]], [[0], [1], [2], [3, 5], [4, 7], [6]], [[0, 1, 2], [3, 5], [4, 7], [6]], [[0, 1, 2, 3, 5], [4, 7], [6]]] :=
  of_decide_eq_true checkedBatch1705.2.1

theorem checked1707 : fastSearch 0 13 [2, 1, 0, 3, 5, 4, 7, 6] = out1707 :=
  of_decide_eq_true checkedBatch1705.2.2.1

theorem checked1708 : fastSearch 0 13 [1, 0, 3, 2, 5, 4, 7, 6] = out1708 :=
  of_decide_eq_true checkedBatch1705.2.2.2.1

theorem checked1709 : fastSearch 0 11 [0, 3, 5, 2, 7, 1, 4, 6] = out1709 :=
  of_decide_eq_true checkedBatch1705.2.2.2.2

def out1710 : List Schedule := []

def out1711 : List Schedule := []

def out1712 : List Schedule := []

private theorem checkedBatch1710 :
    (decide (fastSearch 0 11 [0, 3, 5, 2, 1, 7, 6, 4] = out1710) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 2, 5, 7, 1, 6, 4] = out1711) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 5, 2, 7, 1, 6, 4] = out1712) = true) ∧
    (decide (fastNext 0 [0, 3, 2, 5, 1, 7, 4, 6] = [[[0], [3], [2, 5], [1, 7], [4], [6]],
      [[0], [3], [2, 5], [1], [7], [4, 6]],
      [[0], [3], [2], [5], [1, 7], [4, 6]],
      [[0, 3], [2, 5], [1, 7], [4, 6]]]) = true) ∧
    (decide (fastNext 0 [0, 3, 2, 1, 5, 4, 7, 6] = [[[0], [3], [2], [1, 5], [4, 7], [6]]]) = true) := by decide +kernel

theorem checked1710 : fastSearch 0 11 [0, 3, 5, 2, 1, 7, 6, 4] = out1710 :=
  of_decide_eq_true checkedBatch1710.1

theorem checked1711 : fastSearch 0 11 [0, 3, 2, 5, 7, 1, 6, 4] = out1711 :=
  of_decide_eq_true checkedBatch1710.2.1

theorem checked1712 : fastSearch 0 11 [3, 0, 5, 2, 7, 1, 6, 4] = out1712 :=
  of_decide_eq_true checkedBatch1710.2.2.1

theorem next1713 : fastNext 0 [0, 3, 2, 5, 1, 7, 4, 6] = [[[0], [3], [2, 5], [1, 7], [4], [6]], [[0], [3], [2, 5], [1], [7], [4, 6]], [[0], [3], [2], [5], [1, 7], [4, 6]], [[0, 3], [2, 5], [1, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch1710.2.2.2.1

theorem next1714 : fastNext 0 [0, 3, 2, 1, 5, 4, 7, 6] = [[[0], [3], [2], [1, 5], [4, 7], [6]]] :=
  of_decide_eq_true checkedBatch1710.2.2.2.2

def out1715 : List Schedule := []

def out1716 : List Schedule := []

def out1717 : List Schedule := []

def out1718 : List Schedule := []

def out1719 : List Schedule := []

private theorem checkedBatch1715 :
    (decide (fastSearch 0 13 [3, 2, 1, 0, 5, 4, 7, 6] = out1715) = true) ∧
    (decide (fastSearch 0 11 [0, 5, 2, 4, 1, 7, 3, 6] = out1716) = true) ∧
    (decide (fastSearch 0 11 [0, 5, 2, 1, 7, 4, 3, 6] = out1717) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 5, 7, 4, 1, 3, 6] = out1718) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 5, 7, 4, 1, 3, 6] = out1719) = true) := by decide +kernel

theorem checked1715 : fastSearch 0 13 [3, 2, 1, 0, 5, 4, 7, 6] = out1715 :=
  of_decide_eq_true checkedBatch1715.1

theorem checked1716 : fastSearch 0 11 [0, 5, 2, 4, 1, 7, 3, 6] = out1716 :=
  of_decide_eq_true checkedBatch1715.2.1

theorem checked1717 : fastSearch 0 11 [0, 5, 2, 1, 7, 4, 3, 6] = out1717 :=
  of_decide_eq_true checkedBatch1715.2.2.1

theorem checked1718 : fastSearch 0 11 [0, 2, 5, 7, 4, 1, 3, 6] = out1718 :=
  of_decide_eq_true checkedBatch1715.2.2.2.1

theorem checked1719 : fastSearch 0 11 [2, 0, 5, 7, 4, 1, 3, 6] = out1719 :=
  of_decide_eq_true checkedBatch1715.2.2.2.2

end MarkedDeterminantCoverage0
