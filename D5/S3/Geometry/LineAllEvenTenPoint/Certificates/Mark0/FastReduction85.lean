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

def out1700 : List Schedule := []

theorem checked1700 : fastSearch 0 11 [1, 0, 5, 2, 7, 3, 6, 4] = out1700 := by decide +kernel

def out1701 : List Schedule := []

theorem checked1701 : fastSearch 0 11 [0, 5, 2, 1, 7, 3, 6, 4] = out1701 := by decide +kernel

def out1702 : List Schedule := []

theorem checked1702 : fastSearch 0 11 [5, 2, 1, 0, 7, 3, 6, 4] = out1702 := by decide +kernel

theorem next1703 : fastNext 0 [0, 1, 2, 5, 3, 7, 4, 6] = [[[0], [1, 2, 5], [3], [7], [4], [6]], [[0], [1, 2], [5], [3, 7], [4], [6]], [[0], [1], [2, 5], [3, 7], [4], [6]], [[0, 1, 2, 5], [3, 7], [4], [6]], [[0], [1, 2], [5], [3], [7], [4, 6]], [[0], [1], [2, 5], [3], [7], [4, 6]], [[0, 1, 2, 5], [3], [7], [4, 6]], [[0], [1], [2], [5], [3, 7], [4, 6]], [[0, 1, 2], [5], [3, 7], [4, 6]], [[0, 1], [2, 5], [3, 7], [4, 6]], [[0], [1, 2, 5], [3, 7], [4, 6]], [[0, 1, 2, 5], [3, 7], [4, 6]]] := by decide +kernel

def out1704 : List Schedule := []

theorem checked1704 : fastSearch 0 12 [2, 1, 0, 5, 3, 7, 4, 6] = out1704 := by decide +kernel

def out1705 : List Schedule := []

theorem checked1705 : fastSearch 0 12 [5, 3, 2, 1, 0, 7, 4, 6] = out1705 := by decide +kernel

theorem next1706 : fastNext 0 [0, 1, 2, 3, 5, 4, 7, 6] = [[[0], [1, 2, 3], [5], [4], [7], [6]], [[0], [1, 2], [3, 5], [4], [7], [6]], [[0], [1], [2, 3, 5], [4], [7], [6]], [[0, 1], [2, 3, 5], [4], [7], [6]], [[0, 1, 2, 3, 5], [4], [7], [6]], [[0], [1, 2], [3], [5], [4, 7], [6]], [[0], [1], [2, 3], [5], [4, 7], [6]], [[0, 1, 2, 3], [5], [4, 7], [6]], [[0], [1], [2], [3, 5], [4, 7], [6]], [[0, 1, 2], [3, 5], [4, 7], [6]], [[0, 1, 2, 3, 5], [4, 7], [6]]] := by decide +kernel

def out1707 : List Schedule := []

theorem checked1707 : fastSearch 0 13 [2, 1, 0, 3, 5, 4, 7, 6] = out1707 := by decide +kernel

def out1708 : List Schedule := []

theorem checked1708 : fastSearch 0 13 [1, 0, 3, 2, 5, 4, 7, 6] = out1708 := by decide +kernel

def out1709 : List Schedule := []

theorem checked1709 : fastSearch 0 11 [0, 3, 5, 2, 7, 1, 4, 6] = out1709 := by decide +kernel

def out1710 : List Schedule := []

theorem checked1710 : fastSearch 0 11 [0, 3, 5, 2, 1, 7, 6, 4] = out1710 := by decide +kernel

def out1711 : List Schedule := []

theorem checked1711 : fastSearch 0 11 [0, 3, 2, 5, 7, 1, 6, 4] = out1711 := by decide +kernel

def out1712 : List Schedule := []

theorem checked1712 : fastSearch 0 11 [3, 0, 5, 2, 7, 1, 6, 4] = out1712 := by decide +kernel

theorem next1713 : fastNext 0 [0, 3, 2, 5, 1, 7, 4, 6] = [[[0], [3], [2, 5], [1, 7], [4], [6]], [[0], [3], [2, 5], [1], [7], [4, 6]], [[0], [3], [2], [5], [1, 7], [4, 6]], [[0, 3], [2, 5], [1, 7], [4, 6]]] := by decide +kernel

theorem next1714 : fastNext 0 [0, 3, 2, 1, 5, 4, 7, 6] = [[[0], [3], [2], [1, 5], [4, 7], [6]]] := by decide +kernel

def out1715 : List Schedule := []

theorem checked1715 : fastSearch 0 13 [3, 2, 1, 0, 5, 4, 7, 6] = out1715 := by decide +kernel

def out1716 : List Schedule := []

theorem checked1716 : fastSearch 0 11 [0, 5, 2, 4, 1, 7, 3, 6] = out1716 := by decide +kernel

def out1717 : List Schedule := []

theorem checked1717 : fastSearch 0 11 [0, 5, 2, 1, 7, 4, 3, 6] = out1717 := by decide +kernel

def out1718 : List Schedule := []

theorem checked1718 : fastSearch 0 11 [0, 2, 5, 7, 4, 1, 3, 6] = out1718 := by decide +kernel

def out1719 : List Schedule := []

theorem checked1719 : fastSearch 0 11 [2, 0, 5, 7, 4, 1, 3, 6] = out1719 := by decide +kernel

end MarkedDeterminantCoverage0
