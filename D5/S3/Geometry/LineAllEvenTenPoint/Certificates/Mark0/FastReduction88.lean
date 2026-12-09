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

def out1760 : List Schedule := []

theorem checked1760 : fastSearch 0 11 [7, 2, 1, 0, 4, 6, 3, 5] = out1760 := by decide +kernel

theorem next1761 : fastNext 0 [0, 1, 2, 7, 4, 3, 6, 5] = [[[0], [1, 2, 7], [4], [3], [6], [5]], [[0], [1, 2], [7], [4], [3, 6], [5]], [[0], [1], [2, 7], [4], [3, 6], [5]], [[0, 1, 2, 7], [4], [3, 6], [5]]] := by decide +kernel

def out1762 : List Schedule := []

theorem checked1762 : fastSearch 0 12 [1, 0, 2, 7, 4, 3, 6, 5] = out1762 := by decide +kernel

def out1763 : List Schedule := []

theorem checked1763 : fastSearch 0 12 [2, 1, 0, 7, 4, 3, 6, 5] = out1763 := by decide +kernel

def out1764 : List Schedule := []

theorem checked1764 : fastSearch 0 12 [1, 0, 7, 4, 3, 2, 6, 5] = out1764 := by decide +kernel

def out1765 : List Schedule := []

theorem checked1765 : fastSearch 0 12 [0, 7, 4, 3, 2, 1, 6, 5] = out1765 := by decide +kernel

def out1766 : List Schedule := []

theorem checked1766 : fastSearch 0 12 [7, 4, 3, 2, 1, 0, 6, 5] = out1766 := by decide +kernel

theorem next1767 : fastNext 0 [0, 1, 2, 3, 4, 7, 6, 5] = [[[0], [1, 2, 3], [4], [7], [6], [5]], [[0], [1, 2], [3, 4], [7], [6], [5]], [[0], [1], [2, 3, 4], [7], [6], [5]], [[0, 1], [2, 3, 4], [7], [6], [5]], [[0, 1, 2, 3, 4], [7], [6], [5]], [[0], [1, 2], [3], [4, 7], [6], [5]], [[0], [1], [2, 3], [4, 7], [6], [5]], [[0, 1, 2, 3], [4, 7], [6], [5]], [[0], [1], [2], [3, 4, 7], [6], [5]], [[0, 1], [2], [3, 4, 7], [6], [5]], [[0, 1, 2], [3, 4, 7], [6], [5]], [[0, 1], [2, 3, 4, 7], [6], [5]], [[0], [1, 2, 3, 4, 7], [6], [5]], [[0, 1, 2, 3, 4, 7], [6], [5]]] := by decide +kernel

def out1768 : List Schedule := []

theorem checked1768 : fastSearch 0 13 [1, 0, 2, 3, 4, 7, 6, 5] = out1768 := by decide +kernel

def out1769 : List Schedule := []

theorem checked1769 : fastSearch 0 13 [2, 1, 0, 3, 4, 7, 6, 5] = out1769 := by decide +kernel

def out1770 : List Schedule := []

theorem checked1770 : fastSearch 0 13 [0, 3, 2, 1, 4, 7, 6, 5] = out1770 := by decide +kernel

def out1771 : List Schedule := []

theorem checked1771 : fastSearch 0 13 [3, 2, 1, 0, 4, 7, 6, 5] = out1771 := by decide +kernel

def out1772 : List Schedule := []

theorem checked1772 : fastSearch 0 11 [0, 4, 2, 7, 1, 3, 6, 5] = out1772 := by decide +kernel

def out1773 : List Schedule := []

theorem checked1773 : fastSearch 0 11 [0, 4, 2, 1, 7, 6, 3, 5] = out1773 := by decide +kernel

def out1774 : List Schedule := []

theorem checked1774 : fastSearch 0 11 [0, 2, 4, 7, 1, 6, 3, 5] = out1774 := by decide +kernel

def out1775 : List Schedule := []

theorem checked1775 : fastSearch 0 11 [4, 2, 0, 7, 1, 6, 3, 5] = out1775 := by decide +kernel

theorem next1776 : fastNext 0 [0, 2, 4, 1, 7, 3, 6, 5] = [[[0], [2, 4], [1, 7], [3], [6], [5]], [[0], [2, 4], [1], [7], [3, 6], [5]], [[0], [2], [4], [1, 7], [3, 6], [5]], [[0, 2, 4], [1, 7], [3, 6], [5]]] := by decide +kernel

theorem next1777 : fastNext 0 [0, 2, 1, 4, 3, 7, 6, 5] = [[[0], [2], [1, 4], [3, 7], [6], [5]]] := by decide +kernel

def out1778 : List Schedule := []

theorem checked1778 : fastSearch 0 13 [2, 1, 0, 4, 3, 7, 6, 5] = out1778 := by decide +kernel

def out1779 : List Schedule := []

theorem checked1779 : fastSearch 0 13 [0, 1, 4, 3, 2, 7, 6, 5] = out1779 := by decide +kernel

end MarkedDeterminantCoverage0
