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

def out1720 : List Schedule := []

theorem checked1720 : fastSearch 0 11 [5, 2, 0, 7, 4, 1, 3, 6] = out1720 := by decide +kernel

def out1721 : List Schedule := []

theorem checked1721 : fastSearch 0 11 [0, 5, 2, 1, 4, 7, 6, 3] = out1721 := by decide +kernel

def out1722 : List Schedule := []

theorem checked1722 : fastSearch 0 11 [0, 2, 5, 4, 1, 7, 6, 3] = out1722 := by decide +kernel

def out1723 : List Schedule := []

theorem checked1723 : fastSearch 0 11 [5, 2, 0, 4, 1, 7, 6, 3] = out1723 := by decide +kernel

def out1724 : List Schedule := []

theorem checked1724 : fastSearch 0 11 [0, 2, 5, 1, 7, 4, 6, 3] = out1724 := by decide +kernel

def out1725 : List Schedule := []

theorem checked1725 : fastSearch 0 11 [5, 2, 0, 1, 7, 4, 6, 3] = out1725 := by decide +kernel

def out1726 : List Schedule := []

theorem checked1726 : fastSearch 0 11 [0, 5, 2, 7, 4, 1, 6, 3] = out1726 := by decide +kernel

def out1727 : List Schedule := []

theorem checked1727 : fastSearch 0 11 [5, 2, 0, 7, 4, 1, 6, 3] = out1727 := by decide +kernel

theorem next1728 : fastNext 0 [0, 2, 5, 1, 4, 7, 3, 6] = [[[0], [2, 5], [1, 4], [7], [3], [6]], [[0], [2, 5], [1], [4, 7], [3], [6]], [[0], [2], [5], [1, 4, 7], [3], [6]], [[0, 2], [5], [1, 4, 7], [3], [6]], [[0, 2, 5], [1, 4, 7], [3], [6]], [[0], [2, 5], [1], [4], [7], [3, 6]], [[0], [2], [5], [1, 4], [7], [3, 6]], [[0, 2, 5], [1, 4], [7], [3, 6]], [[0], [2], [5], [1], [4, 7], [3, 6]], [[0, 2, 5], [1], [4, 7], [3, 6]], [[0], [2, 5], [1, 4, 7], [3, 6]], [[0, 2, 5], [1, 4, 7], [3, 6]]] := by decide +kernel

theorem next1729 : fastNext 0 [0, 2, 1, 5, 4, 3, 7, 6] = [[[0], [2], [1, 5], [4], [3, 7], [6]]] := by decide +kernel

def out1730 : List Schedule := []

theorem checked1730 : fastSearch 0 13 [2, 1, 0, 5, 4, 3, 7, 6] = out1730 := by decide +kernel

def out1731 : List Schedule := []

theorem checked1731 : fastSearch 0 13 [1, 0, 5, 4, 3, 2, 7, 6] = out1731 := by decide +kernel

def out1732 : List Schedule := []

theorem checked1732 : fastSearch 0 13 [5, 4, 3, 2, 1, 0, 7, 6] = out1732 := by decide +kernel

def out1733 : List Schedule := []

theorem checked1733 : fastSearch 0 12 [4, 3, 2, 1, 0, 7, 6, 5] = out1733 := by decide +kernel

def out1734 : List Schedule := []

theorem checked1734 : fastSearch 0 11 [0, 2, 7, 3, 1, 4, 6, 5] = out1734 := by decide +kernel

def out1735 : List Schedule := []

theorem checked1735 : fastSearch 0 11 [2, 0, 7, 3, 1, 4, 6, 5] = out1735 := by decide +kernel

def out1736 : List Schedule := []

theorem checked1736 : fastSearch 0 11 [0, 2, 1, 7, 3, 6, 4, 5] = out1736 := by decide +kernel

theorem next1737 : fastNext 0 [0, 2, 1, 3, 7, 4, 6, 5] = [[[0], [2], [1, 3, 7], [4], [6], [5]], [[0, 2], [1, 3, 7], [4], [6], [5]], [[0], [2], [1, 3], [7], [4, 6], [5]], [[0], [2], [1], [3, 7], [4, 6], [5]]] := by decide +kernel

def out1738 : List Schedule := []

theorem checked1738 : fastSearch 0 10 [0, 3, 7, 1, 2, 6, 4, 5] = out1738 := by decide +kernel

def out1739 : List Schedule := []

theorem checked1739 : fastSearch 0 10 [0, 3, 1, 7, 6, 4, 2, 5] = out1739 := by decide +kernel

end MarkedDeterminantCoverage0
