/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction89
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction89.checked1780
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1780 : List Schedule := []

theorem checked1780 : fastSearch 0 13 [1, 0, 4, 3, 2, 7, 6, 5] = out1780 := by decide +kernel

def out1781 : List Schedule := []

theorem checked1781 : fastSearch 0 13 [0, 4, 3, 2, 1, 7, 6, 5] = out1781 := by decide +kernel

def out1782 : List Schedule := []

theorem checked1782 : fastSearch 0 13 [4, 3, 2, 1, 0, 7, 6, 5] = out1782 := by decide +kernel

def out1783 : List Schedule := []

theorem checked1783 : fastSearch 0 13 [1, 0, 2, 3, 7, 6, 5, 4] = out1783 := by decide +kernel

def out1784 : List Schedule := []

theorem checked1784 : fastSearch 0 13 [2, 1, 0, 3, 7, 6, 5, 4] = out1784 := by decide +kernel

def out1785 : List Schedule := []

theorem checked1785 : fastSearch 0 13 [1, 0, 3, 2, 7, 6, 5, 4] = out1785 := by decide +kernel

def out1786 : List Schedule := []

theorem checked1786 : fastSearch 0 13 [0, 3, 2, 1, 7, 6, 5, 4] = out1786 := by decide +kernel

def out1787 : List Schedule := []

theorem checked1787 : fastSearch 0 13 [3, 2, 1, 0, 7, 6, 5, 4] = out1787 := by decide +kernel

def out1788 : List Schedule := []

theorem checked1788 : fastSearch 0 13 [0, 1, 2, 7, 6, 5, 4, 3] = out1788 := by decide +kernel

def out1789 : List Schedule := []

theorem checked1789 : fastSearch 0 13 [1, 0, 2, 7, 6, 5, 4, 3] = out1789 := by decide +kernel

def out1790 : List Schedule := []

theorem checked1790 : fastSearch 0 13 [2, 1, 0, 7, 6, 5, 4, 3] = out1790 := by decide +kernel

def out1791 : List Schedule := []

theorem checked1791 : fastSearch 0 13 [0, 1, 7, 6, 5, 4, 3, 2] = out1791 := by decide +kernel

def out1792 : List Schedule := []

theorem checked1792 : fastSearch 0 13 [1, 0, 7, 6, 5, 4, 3, 2] = out1792 := by decide +kernel

def out1793 : List Schedule := []

theorem checked1793 : fastSearch 0 13 [0, 7, 6, 5, 4, 3, 2, 1] = out1793 := by decide +kernel

theorem next1794 : fastNext 0 (List.range 8) = [[[0], [1, 2, 3], [4], [5], [6], [7]], [[0], [1, 2], [3, 4], [5], [6], [7]], [[0], [1], [2, 3, 4], [5], [6], [7]], [[0, 1], [2, 3, 4], [5], [6], [7]], [[0, 1, 2, 3, 4], [5], [6], [7]], [[0], [1, 2], [3], [4, 5], [6], [7]], [[0], [1], [2, 3], [4, 5], [6], [7]], [[0, 1, 2, 3], [4, 5], [6], [7]], [[0], [1], [2], [3, 4, 5], [6], [7]], [[0, 1], [2], [3, 4, 5], [6], [7]], [[0, 1, 2], [3, 4, 5], [6], [7]], [[0, 1], [2, 3, 4, 5], [6], [7]], [[0], [1, 2, 3, 4, 5], [6], [7]], [[0, 1, 2, 3, 4, 5], [6], [7]], [[0], [1, 2], [3], [4], [5, 6], [7]], [[0], [1], [2, 3], [4], [5, 6], [7]], [[0, 1, 2, 3], [4], [5, 6], [7]], [[0], [1], [2], [3, 4], [5, 6], [7]], [[0, 1, 2], [3, 4], [5, 6], [7]], [[0, 1, 2, 3, 4], [5, 6], [7]], [[0], [1], [2], [3], [4, 5, 6], [7]], [[0, 1], [2], [3], [4, 5, 6], [7]], [[0, 1, 2], [3], [4, 5, 6], [7]], [[0], [1, 2, 3], [4, 5, 6], [7]], [[0, 1, 2, 3], [4, 5, 6], [7]], [[0, 1], [2], [3, 4, 5, 6], [7]], [[0, 1, 2], [3, 4, 5, 6], [7]], [[0], [1], [2, 3, 4, 5, 6], [7]], [[0, 1], [2, 3, 4, 5, 6], [7]], [[0], [1, 2, 3, 4, 5, 6], [7]], [[0, 1, 2, 3, 4, 5, 6], [7]], [[0], [1, 2], [3], [4], [5], [6, 7]], [[0], [1], [2, 3], [4], [5], [6, 7]], [[0, 1, 2, 3], [4], [5], [6, 7]], [[0], [1], [2], [3, 4], [5], [6, 7]], [[0, 1, 2], [3, 4], [5], [6, 7]], [[0, 1, 2, 3, 4], [5], [6, 7]], [[0], [1], [2], [3], [4, 5], [6, 7]], [[0, 1, 2], [3], [4, 5], [6, 7]], [[0, 1], [2, 3], [4, 5], [6, 7]], [[0], [1, 2, 3], [4, 5], [6, 7]], [[0, 1, 2, 3], [4, 5], [6, 7]], [[0], [1, 2], [3, 4, 5], [6, 7]], [[0, 1, 2], [3, 4, 5], [6, 7]], [[0, 1], [2, 3, 4, 5], [6, 7]], [[0, 1, 2, 3, 4, 5], [6, 7]], [[0], [1], [2], [3], [4], [5, 6, 7]], [[0, 1], [2], [3], [4], [5, 6, 7]], [[0, 1, 2], [3], [4], [5, 6, 7]], [[0], [1, 2, 3], [4], [5, 6, 7]], [[0, 1, 2, 3], [4], [5, 6, 7]], [[0], [1, 2], [3, 4], [5, 6, 7]], [[0, 1, 2], [3, 4], [5, 6, 7]], [[0], [1], [2, 3, 4], [5, 6, 7]], [[0, 1], [2, 3, 4], [5, 6, 7]], [[0], [1, 2, 3, 4], [5, 6, 7]], [[0, 1, 2, 3, 4], [5, 6, 7]], [[0, 1], [2], [3], [4, 5, 6, 7]], [[0, 1, 2], [3], [4, 5, 6, 7]], [[0, 1], [2, 3], [4, 5, 6, 7]], [[0], [1, 2, 3], [4, 5, 6, 7]], [[0, 1, 2, 3], [4, 5, 6, 7]], [[0], [1], [2], [3, 4, 5, 6, 7]], [[0, 1], [2], [3, 4, 5, 6, 7]], [[0, 1, 2], [3, 4, 5, 6, 7]], [[0], [1], [2, 3, 4, 5, 6, 7]], [[0, 1], [2, 3, 4, 5, 6, 7]], [[0], [1, 2, 3, 4, 5, 6, 7]]] := by decide +kernel

end MarkedDeterminantCoverage0
