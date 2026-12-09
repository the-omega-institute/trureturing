/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction86
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction86.checked1720
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1720 : List Schedule := []

theorem checked1720 : fastSearch 7 10 [0, 2, 6, 5, 1, 4, 3, 7] = out1720 := by decide +kernel

def out1721 : List Schedule := []

theorem checked1721 : fastSearch 7 10 [6, 2, 0, 5, 1, 4, 3, 7] = out1721 := by decide +kernel

def out1722 : List Schedule := []

theorem checked1722 : fastSearch 7 10 [6, 2, 0, 1, 5, 3, 7, 4] = out1722 := by decide +kernel

def out1723 : List Schedule := []

theorem checked1723 : fastSearch 7 10 [6, 2, 0, 1, 5, 7, 4, 3] = out1723 := by decide +kernel

def out1724 : List Schedule := []

theorem checked1724 : fastSearch 7 10 [0, 6, 2, 5, 1, 7, 4, 3] = out1724 := by decide +kernel

def out1725 : List Schedule := []

theorem checked1725 : fastSearch 7 10 [6, 2, 0, 5, 1, 7, 4, 3] = out1725 := by decide +kernel

theorem next1726 : fastNext 7 [0, 2, 6, 1, 5, 3, 4, 7] = [[[0, 2, 6], [1], [5], [3], [4], [7]], [[0, 2], [6], [1, 5], [3], [4], [7]], [[0], [2, 6], [1, 5], [3], [4], [7]], [[0, 2], [6], [1], [5], [3, 4], [7]], [[0], [2, 6], [1], [5], [3, 4], [7]], [[0], [2], [6], [1, 5], [3, 4], [7]], [[0, 2, 6], [1, 5], [3, 4], [7]], [[0, 2, 6], [1], [5], [3], [4, 7]], [[0, 2, 6], [1], [5], [3, 4, 7]], [[0, 2], [6], [1, 5], [3, 4, 7]], [[0], [2, 6], [1, 5], [3, 4, 7]], [[0, 2, 6], [1, 5], [3, 4, 7]]] := by decide +kernel

def out1727 : List Schedule := []

theorem checked1727 : fastSearch 7 11 [2, 0, 6, 1, 5, 3, 7, 4] = out1727 := by decide +kernel

theorem next1728 : fastNext 7 [0, 2, 1, 6, 3, 5, 4, 7] = [[[0, 2], [1, 6], [3], [5], [4], [7]], [[0, 2], [1], [6], [3, 5], [4], [7]], [[0], [2], [1, 6], [3, 5], [4], [7]], [[0, 2], [1, 6], [3, 5], [4, 7]]] := by decide +kernel

def out1729 : List Schedule := []

theorem checked1729 : fastSearch 7 11 [6, 1, 0, 3, 2, 5, 4, 7] = out1729 := by decide +kernel

def out1730 : List Schedule := []

theorem checked1730 : fastSearch 7 11 [1, 0, 6, 3, 5, 2, 4, 7] = out1730 := by decide +kernel

def out1731 : List Schedule := []

theorem checked1731 : fastSearch 7 11 [0, 6, 1, 3, 5, 2, 4, 7] = out1731 := by decide +kernel

def out1732 : List Schedule := []

theorem checked1732 : fastSearch 7 11 [6, 1, 0, 3, 2, 5, 7, 4] = out1732 := by decide +kernel

theorem next1733 : fastNext 7 [0, 1, 6, 3, 2, 5, 4, 7] = [[[0, 1, 6], [3], [2], [5], [4], [7]], [[0, 1], [6], [3], [2, 5], [4], [7]], [[0], [1, 6], [3], [2, 5], [4], [7]], [[0, 1, 6], [3], [2], [5], [4, 7]]] := by decide +kernel

def out1734 : List Schedule := []

theorem checked1734 : fastSearch 7 12 [6, 3, 2, 1, 0, 5, 4, 7] = out1734 := by decide +kernel

def out1735 : List Schedule := []

theorem checked1735 : fastSearch 7 12 [2, 1, 0, 3, 6, 5, 7, 4] = out1735 := by decide +kernel

def out1736 : List Schedule := []

theorem checked1736 : fastSearch 7 12 [0, 3, 2, 1, 6, 5, 7, 4] = out1736 := by decide +kernel

def out1737 : List Schedule := []

theorem checked1737 : fastSearch 7 12 [3, 2, 1, 0, 6, 5, 7, 4] = out1737 := by decide +kernel

def out1738 : List Schedule := []

theorem checked1738 : fastSearch 7 12 [0, 1, 6, 3, 2, 5, 7, 4] = out1738 := by decide +kernel

def out1739 : List Schedule := []

theorem checked1739 : fastSearch 7 12 [0, 6, 3, 2, 1, 5, 7, 4] = out1739 := by decide +kernel

end MarkedDeterminantCoverage7
