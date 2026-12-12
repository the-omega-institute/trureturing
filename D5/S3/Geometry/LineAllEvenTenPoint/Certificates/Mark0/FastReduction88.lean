/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction88
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction88.checked1760
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1760 : List Schedule := []

def out1762 : List Schedule := []

def out1763 : List Schedule := []

def out1764 : List Schedule := []

private theorem checkedBatch1760 :
    (decide (fastSearch 0 11 [7, 2, 1, 0, 4, 6, 3, 5] = out1760) = true) ∧
    (decide (fastNext 0 [0, 1, 2, 7, 4, 3, 6, 5] = [[[0], [1, 2, 7], [4], [3], [6], [5]],
      [[0], [1, 2], [7], [4], [3, 6], [5]],
      [[0], [1], [2, 7], [4], [3, 6], [5]],
      [[0, 1, 2, 7], [4], [3, 6], [5]]]) = true) ∧
    (decide (fastSearch 0 12 [1, 0, 2, 7, 4, 3, 6, 5] = out1762) = true) ∧
    (decide (fastSearch 0 12 [2, 1, 0, 7, 4, 3, 6, 5] = out1763) = true) ∧
    (decide (fastSearch 0 12 [1, 0, 7, 4, 3, 2, 6, 5] = out1764) = true) := by decide +kernel

theorem checked1760 : fastSearch 0 11 [7, 2, 1, 0, 4, 6, 3, 5] = out1760 :=
  of_decide_eq_true checkedBatch1760.1

theorem next1761 : fastNext 0 [0, 1, 2, 7, 4, 3, 6, 5] = [[[0], [1, 2, 7], [4], [3], [6], [5]], [[0], [1, 2], [7], [4], [3, 6], [5]], [[0], [1], [2, 7], [4], [3, 6], [5]], [[0, 1, 2, 7], [4], [3, 6], [5]]] :=
  of_decide_eq_true checkedBatch1760.2.1

theorem checked1762 : fastSearch 0 12 [1, 0, 2, 7, 4, 3, 6, 5] = out1762 :=
  of_decide_eq_true checkedBatch1760.2.2.1

theorem checked1763 : fastSearch 0 12 [2, 1, 0, 7, 4, 3, 6, 5] = out1763 :=
  of_decide_eq_true checkedBatch1760.2.2.2.1

theorem checked1764 : fastSearch 0 12 [1, 0, 7, 4, 3, 2, 6, 5] = out1764 :=
  of_decide_eq_true checkedBatch1760.2.2.2.2

def out1765 : List Schedule := []

def out1766 : List Schedule := []

def out1768 : List Schedule := []

def out1769 : List Schedule := []

private theorem checkedBatch1765 :
    (decide (fastSearch 0 12 [0, 7, 4, 3, 2, 1, 6, 5] = out1765) = true) ∧
    (decide (fastSearch 0 12 [7, 4, 3, 2, 1, 0, 6, 5] = out1766) = true) ∧
    (decide (fastNext 0 [0, 1, 2, 3, 4, 7, 6, 5] = [[[0], [1, 2, 3], [4], [7], [6], [5]],
      [[0], [1, 2], [3, 4], [7], [6], [5]],
      [[0], [1], [2, 3, 4], [7], [6], [5]],
      [[0, 1], [2, 3, 4], [7], [6], [5]],
      [[0, 1, 2, 3, 4], [7], [6], [5]],
      [[0], [1, 2], [3], [4, 7], [6], [5]],
      [[0], [1], [2, 3], [4, 7], [6], [5]],
      [[0, 1, 2, 3], [4, 7], [6], [5]],
      [[0], [1], [2], [3, 4, 7], [6], [5]],
      [[0, 1], [2], [3, 4, 7], [6], [5]],
      [[0, 1, 2], [3, 4, 7], [6], [5]],
      [[0, 1], [2, 3, 4, 7], [6], [5]],
      [[0], [1, 2, 3, 4, 7], [6], [5]],
      [[0, 1, 2, 3, 4, 7], [6], [5]]]) = true) ∧
    (decide (fastSearch 0 13 [1, 0, 2, 3, 4, 7, 6, 5] = out1768) = true) ∧
    (decide (fastSearch 0 13 [2, 1, 0, 3, 4, 7, 6, 5] = out1769) = true) := by decide +kernel

theorem checked1765 : fastSearch 0 12 [0, 7, 4, 3, 2, 1, 6, 5] = out1765 :=
  of_decide_eq_true checkedBatch1765.1

theorem checked1766 : fastSearch 0 12 [7, 4, 3, 2, 1, 0, 6, 5] = out1766 :=
  of_decide_eq_true checkedBatch1765.2.1

theorem next1767 : fastNext 0 [0, 1, 2, 3, 4, 7, 6, 5] = [[[0], [1, 2, 3], [4], [7], [6], [5]], [[0], [1, 2], [3, 4], [7], [6], [5]], [[0], [1], [2, 3, 4], [7], [6], [5]], [[0, 1], [2, 3, 4], [7], [6], [5]], [[0, 1, 2, 3, 4], [7], [6], [5]], [[0], [1, 2], [3], [4, 7], [6], [5]], [[0], [1], [2, 3], [4, 7], [6], [5]], [[0, 1, 2, 3], [4, 7], [6], [5]], [[0], [1], [2], [3, 4, 7], [6], [5]], [[0, 1], [2], [3, 4, 7], [6], [5]], [[0, 1, 2], [3, 4, 7], [6], [5]], [[0, 1], [2, 3, 4, 7], [6], [5]], [[0], [1, 2, 3, 4, 7], [6], [5]], [[0, 1, 2, 3, 4, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch1765.2.2.1

theorem checked1768 : fastSearch 0 13 [1, 0, 2, 3, 4, 7, 6, 5] = out1768 :=
  of_decide_eq_true checkedBatch1765.2.2.2.1

theorem checked1769 : fastSearch 0 13 [2, 1, 0, 3, 4, 7, 6, 5] = out1769 :=
  of_decide_eq_true checkedBatch1765.2.2.2.2

def out1770 : List Schedule := []

def out1771 : List Schedule := []

def out1772 : List Schedule := []

def out1773 : List Schedule := []

def out1774 : List Schedule := []

private theorem checkedBatch1770 :
    (decide (fastSearch 0 13 [0, 3, 2, 1, 4, 7, 6, 5] = out1770) = true) ∧
    (decide (fastSearch 0 13 [3, 2, 1, 0, 4, 7, 6, 5] = out1771) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 2, 7, 1, 3, 6, 5] = out1772) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 2, 1, 7, 6, 3, 5] = out1773) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 4, 7, 1, 6, 3, 5] = out1774) = true) := by decide +kernel

theorem checked1770 : fastSearch 0 13 [0, 3, 2, 1, 4, 7, 6, 5] = out1770 :=
  of_decide_eq_true checkedBatch1770.1

theorem checked1771 : fastSearch 0 13 [3, 2, 1, 0, 4, 7, 6, 5] = out1771 :=
  of_decide_eq_true checkedBatch1770.2.1

theorem checked1772 : fastSearch 0 11 [0, 4, 2, 7, 1, 3, 6, 5] = out1772 :=
  of_decide_eq_true checkedBatch1770.2.2.1

theorem checked1773 : fastSearch 0 11 [0, 4, 2, 1, 7, 6, 3, 5] = out1773 :=
  of_decide_eq_true checkedBatch1770.2.2.2.1

theorem checked1774 : fastSearch 0 11 [0, 2, 4, 7, 1, 6, 3, 5] = out1774 :=
  of_decide_eq_true checkedBatch1770.2.2.2.2

def out1775 : List Schedule := []

def out1778 : List Schedule := []

def out1779 : List Schedule := []

private theorem checkedBatch1775 :
    (decide (fastSearch 0 11 [4, 2, 0, 7, 1, 6, 3, 5] = out1775) = true) ∧
    (decide (fastNext 0 [0, 2, 4, 1, 7, 3, 6, 5] = [[[0], [2, 4], [1, 7], [3], [6], [5]],
      [[0], [2, 4], [1], [7], [3, 6], [5]],
      [[0], [2], [4], [1, 7], [3, 6], [5]],
      [[0, 2, 4], [1, 7], [3, 6], [5]]]) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 4, 3, 7, 6, 5] = [[[0], [2], [1, 4], [3, 7], [6], [5]]]) = true) ∧
    (decide (fastSearch 0 13 [2, 1, 0, 4, 3, 7, 6, 5] = out1778) = true) ∧
    (decide (fastSearch 0 13 [0, 1, 4, 3, 2, 7, 6, 5] = out1779) = true) := by decide +kernel

theorem checked1775 : fastSearch 0 11 [4, 2, 0, 7, 1, 6, 3, 5] = out1775 :=
  of_decide_eq_true checkedBatch1775.1

theorem next1776 : fastNext 0 [0, 2, 4, 1, 7, 3, 6, 5] = [[[0], [2, 4], [1, 7], [3], [6], [5]], [[0], [2, 4], [1], [7], [3, 6], [5]], [[0], [2], [4], [1, 7], [3, 6], [5]], [[0, 2, 4], [1, 7], [3, 6], [5]]] :=
  of_decide_eq_true checkedBatch1775.2.1

theorem next1777 : fastNext 0 [0, 2, 1, 4, 3, 7, 6, 5] = [[[0], [2], [1, 4], [3, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch1775.2.2.1

theorem checked1778 : fastSearch 0 13 [2, 1, 0, 4, 3, 7, 6, 5] = out1778 :=
  of_decide_eq_true checkedBatch1775.2.2.2.1

theorem checked1779 : fastSearch 0 13 [0, 1, 4, 3, 2, 7, 6, 5] = out1779 :=
  of_decide_eq_true checkedBatch1775.2.2.2.2

end MarkedDeterminantCoverage0
