/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction86
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction86.checked1720
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1720 : List Schedule := []

def out1721 : List Schedule := []

def out1722 : List Schedule := []

def out1723 : List Schedule := []

def out1724 : List Schedule := []

private theorem checkedBatch1720 :
    (decide (fastSearch 0 11 [5, 2, 0, 7, 4, 1, 3, 6] = out1720) = true) ∧
    (decide (fastSearch 0 11 [0, 5, 2, 1, 4, 7, 6, 3] = out1721) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 5, 4, 1, 7, 6, 3] = out1722) = true) ∧
    (decide (fastSearch 0 11 [5, 2, 0, 4, 1, 7, 6, 3] = out1723) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 5, 1, 7, 4, 6, 3] = out1724) = true) := by decide +kernel

theorem checked1720 : fastSearch 0 11 [5, 2, 0, 7, 4, 1, 3, 6] = out1720 :=
  of_decide_eq_true checkedBatch1720.1

theorem checked1721 : fastSearch 0 11 [0, 5, 2, 1, 4, 7, 6, 3] = out1721 :=
  of_decide_eq_true checkedBatch1720.2.1

theorem checked1722 : fastSearch 0 11 [0, 2, 5, 4, 1, 7, 6, 3] = out1722 :=
  of_decide_eq_true checkedBatch1720.2.2.1

theorem checked1723 : fastSearch 0 11 [5, 2, 0, 4, 1, 7, 6, 3] = out1723 :=
  of_decide_eq_true checkedBatch1720.2.2.2.1

theorem checked1724 : fastSearch 0 11 [0, 2, 5, 1, 7, 4, 6, 3] = out1724 :=
  of_decide_eq_true checkedBatch1720.2.2.2.2

def out1725 : List Schedule := []

def out1726 : List Schedule := []

def out1727 : List Schedule := []

private theorem checkedBatch1725 :
    (decide (fastSearch 0 11 [5, 2, 0, 1, 7, 4, 6, 3] = out1725) = true) ∧
    (decide (fastSearch 0 11 [0, 5, 2, 7, 4, 1, 6, 3] = out1726) = true) ∧
    (decide (fastSearch 0 11 [5, 2, 0, 7, 4, 1, 6, 3] = out1727) = true) ∧
    (decide (fastNext 0 [0, 2, 5, 1, 4, 7, 3, 6] = [[[0], [2, 5], [1, 4], [7], [3], [6]],
      [[0], [2, 5], [1], [4, 7], [3], [6]],
      [[0], [2], [5], [1, 4, 7], [3], [6]],
      [[0, 2], [5], [1, 4, 7], [3], [6]],
      [[0, 2, 5], [1, 4, 7], [3], [6]],
      [[0], [2, 5], [1], [4], [7], [3, 6]],
      [[0], [2], [5], [1, 4], [7], [3, 6]],
      [[0, 2, 5], [1, 4], [7], [3, 6]],
      [[0], [2], [5], [1], [4, 7], [3, 6]],
      [[0, 2, 5], [1], [4, 7], [3, 6]],
      [[0], [2, 5], [1, 4, 7], [3, 6]],
      [[0, 2, 5], [1, 4, 7], [3, 6]]]) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 5, 4, 3, 7, 6] = [[[0], [2], [1, 5], [4], [3, 7], [6]]]) = true) := by decide +kernel

theorem checked1725 : fastSearch 0 11 [5, 2, 0, 1, 7, 4, 6, 3] = out1725 :=
  of_decide_eq_true checkedBatch1725.1

theorem checked1726 : fastSearch 0 11 [0, 5, 2, 7, 4, 1, 6, 3] = out1726 :=
  of_decide_eq_true checkedBatch1725.2.1

theorem checked1727 : fastSearch 0 11 [5, 2, 0, 7, 4, 1, 6, 3] = out1727 :=
  of_decide_eq_true checkedBatch1725.2.2.1

theorem next1728 : fastNext 0 [0, 2, 5, 1, 4, 7, 3, 6] = [[[0], [2, 5], [1, 4], [7], [3], [6]], [[0], [2, 5], [1], [4, 7], [3], [6]], [[0], [2], [5], [1, 4, 7], [3], [6]], [[0, 2], [5], [1, 4, 7], [3], [6]], [[0, 2, 5], [1, 4, 7], [3], [6]], [[0], [2, 5], [1], [4], [7], [3, 6]], [[0], [2], [5], [1, 4], [7], [3, 6]], [[0, 2, 5], [1, 4], [7], [3, 6]], [[0], [2], [5], [1], [4, 7], [3, 6]], [[0, 2, 5], [1], [4, 7], [3, 6]], [[0], [2, 5], [1, 4, 7], [3, 6]], [[0, 2, 5], [1, 4, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch1725.2.2.2.1

theorem next1729 : fastNext 0 [0, 2, 1, 5, 4, 3, 7, 6] = [[[0], [2], [1, 5], [4], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch1725.2.2.2.2

def out1730 : List Schedule := []

def out1731 : List Schedule := []

def out1732 : List Schedule := []

def out1733 : List Schedule := []

def out1734 : List Schedule := []

private theorem checkedBatch1730 :
    (decide (fastSearch 0 13 [2, 1, 0, 5, 4, 3, 7, 6] = out1730) = true) ∧
    (decide (fastSearch 0 13 [1, 0, 5, 4, 3, 2, 7, 6] = out1731) = true) ∧
    (decide (fastSearch 0 13 [5, 4, 3, 2, 1, 0, 7, 6] = out1732) = true) ∧
    (decide (fastSearch 0 12 [4, 3, 2, 1, 0, 7, 6, 5] = out1733) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 7, 3, 1, 4, 6, 5] = out1734) = true) := by decide +kernel

theorem checked1730 : fastSearch 0 13 [2, 1, 0, 5, 4, 3, 7, 6] = out1730 :=
  of_decide_eq_true checkedBatch1730.1

theorem checked1731 : fastSearch 0 13 [1, 0, 5, 4, 3, 2, 7, 6] = out1731 :=
  of_decide_eq_true checkedBatch1730.2.1

theorem checked1732 : fastSearch 0 13 [5, 4, 3, 2, 1, 0, 7, 6] = out1732 :=
  of_decide_eq_true checkedBatch1730.2.2.1

theorem checked1733 : fastSearch 0 12 [4, 3, 2, 1, 0, 7, 6, 5] = out1733 :=
  of_decide_eq_true checkedBatch1730.2.2.2.1

theorem checked1734 : fastSearch 0 11 [0, 2, 7, 3, 1, 4, 6, 5] = out1734 :=
  of_decide_eq_true checkedBatch1730.2.2.2.2

def out1735 : List Schedule := []

def out1736 : List Schedule := []

def out1738 : List Schedule := []

def out1739 : List Schedule := []

private theorem checkedBatch1735 :
    (decide (fastSearch 0 11 [2, 0, 7, 3, 1, 4, 6, 5] = out1735) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 1, 7, 3, 6, 4, 5] = out1736) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 3, 7, 4, 6, 5] = [[[0], [2], [1, 3, 7], [4], [6], [5]],
      [[0, 2], [1, 3, 7], [4], [6], [5]],
      [[0], [2], [1, 3], [7], [4, 6], [5]],
      [[0], [2], [1], [3, 7], [4, 6], [5]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 7, 1, 2, 6, 4, 5] = out1738) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 1, 7, 6, 4, 2, 5] = out1739) = true) := by decide +kernel

theorem checked1735 : fastSearch 0 11 [2, 0, 7, 3, 1, 4, 6, 5] = out1735 :=
  of_decide_eq_true checkedBatch1735.1

theorem checked1736 : fastSearch 0 11 [0, 2, 1, 7, 3, 6, 4, 5] = out1736 :=
  of_decide_eq_true checkedBatch1735.2.1

theorem next1737 : fastNext 0 [0, 2, 1, 3, 7, 4, 6, 5] = [[[0], [2], [1, 3, 7], [4], [6], [5]], [[0, 2], [1, 3, 7], [4], [6], [5]], [[0], [2], [1, 3], [7], [4, 6], [5]], [[0], [2], [1], [3, 7], [4, 6], [5]]] :=
  of_decide_eq_true checkedBatch1735.2.2.1

theorem checked1738 : fastSearch 0 10 [0, 3, 7, 1, 2, 6, 4, 5] = out1738 :=
  of_decide_eq_true checkedBatch1735.2.2.2.1

theorem checked1739 : fastSearch 0 10 [0, 3, 1, 7, 6, 4, 2, 5] = out1739 :=
  of_decide_eq_true checkedBatch1735.2.2.2.2

end MarkedDeterminantCoverage0
