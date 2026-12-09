/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction87
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction87.checked1740
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1740 : List Schedule := []

theorem checked1740 : fastSearch 0 10 [3, 0, 1, 7, 6, 4, 2, 5] = out1740 := by decide +kernel

theorem next1741 : fastNext 0 [0, 3, 1, 7, 2, 4, 6, 5] = [[[0], [3], [1, 7], [2, 4], [6], [5]], [[0], [3], [1, 7], [2], [4, 6], [5]], [[0], [3], [1], [7], [2, 4, 6], [5]], [[0, 3], [1], [7], [2, 4, 6], [5]]] := by decide +kernel

def out1742 : List Schedule := []

theorem checked1742 : fastSearch 0 10 [0, 7, 3, 1, 2, 6, 4, 5] = out1742 := by decide +kernel

def out1743 : List Schedule := []

theorem checked1743 : fastSearch 0 10 [0, 1, 7, 3, 6, 2, 4, 5] = out1743 := by decide +kernel

def out1744 : List Schedule := []

theorem checked1744 : fastSearch 0 10 [7, 3, 1, 0, 6, 2, 4, 5] = out1744 := by decide +kernel

def out1745 : List Schedule := []

theorem checked1745 : fastSearch 0 10 [0, 3, 1, 7, 2, 6, 5, 4] = out1745 := by decide +kernel

def out1746 : List Schedule := []

theorem checked1746 : fastSearch 0 10 [0, 1, 7, 3, 2, 6, 5, 4] = out1746 := by decide +kernel

def out1747 : List Schedule := []

theorem checked1747 : fastSearch 0 10 [7, 3, 1, 0, 2, 6, 5, 4] = out1747 := by decide +kernel

def out1748 : List Schedule := []

theorem checked1748 : fastSearch 0 10 [0, 1, 3, 7, 6, 2, 5, 4] = out1748 := by decide +kernel

def out1749 : List Schedule := []

theorem checked1749 : fastSearch 0 10 [3, 1, 0, 7, 6, 2, 5, 4] = out1749 := by decide +kernel

def out1750 : List Schedule := []

theorem checked1750 : fastSearch 0 10 [1, 0, 7, 3, 6, 2, 5, 4] = out1750 := by decide +kernel

def out1751 : List Schedule := []

theorem checked1751 : fastSearch 0 10 [0, 7, 3, 1, 6, 2, 5, 4] = out1751 := by decide +kernel

def out1752 : List Schedule := []

theorem checked1752 : fastSearch 0 10 [7, 3, 1, 0, 6, 2, 5, 4] = out1752 := by decide +kernel

theorem next1753 : fastNext 0 [0, 1, 3, 7, 2, 6, 4, 5] = [[[0], [1, 3, 7], [2], [6], [4], [5]], [[0], [1, 3], [7], [2, 6], [4], [5]], [[0], [1], [3, 7], [2, 6], [4], [5]], [[0, 1, 3, 7], [2, 6], [4], [5]], [[0], [1, 3], [7], [2], [6], [4, 5]], [[0], [1], [3, 7], [2], [6], [4, 5]], [[0, 1, 3, 7], [2], [6], [4, 5]], [[0], [1], [3], [7], [2, 6], [4, 5]], [[0, 1, 3], [7], [2, 6], [4, 5]], [[0, 1], [3, 7], [2, 6], [4, 5]], [[0], [1, 3, 7], [2, 6], [4, 5]], [[0, 1, 3, 7], [2, 6], [4, 5]]] := by decide +kernel

def out1754 : List Schedule := []

theorem checked1754 : fastSearch 0 11 [3, 1, 0, 7, 2, 6, 4, 5] = out1754 := by decide +kernel

theorem next1755 : fastNext 0 [0, 1, 3, 2, 7, 4, 6, 5] = [[[0], [1, 3], [2, 7], [4], [6], [5]], [[0], [1, 3], [2], [7], [4, 6], [5]], [[0], [1], [3], [2, 7], [4, 6], [5]], [[0, 1, 3], [2, 7], [4, 6], [5]]] := by decide +kernel

def out1756 : List Schedule := []

theorem checked1756 : fastSearch 0 12 [3, 2, 1, 0, 7, 4, 6, 5] = out1756 := by decide +kernel

def out1757 : List Schedule := []

theorem checked1757 : fastSearch 0 11 [0, 7, 2, 1, 4, 3, 6, 5] = out1757 := by decide +kernel

def out1758 : List Schedule := []

theorem checked1758 : fastSearch 0 11 [0, 2, 1, 7, 4, 6, 3, 5] = out1758 := by decide +kernel

def out1759 : List Schedule := []

theorem checked1759 : fastSearch 0 11 [0, 1, 7, 2, 4, 6, 3, 5] = out1759 := by decide +kernel

end MarkedDeterminantCoverage0
