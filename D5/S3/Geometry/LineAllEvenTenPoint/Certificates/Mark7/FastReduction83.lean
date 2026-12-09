/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction83
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction83.checked1660
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1660 : List Schedule := []

theorem checked1660 : fastSearch 7 10 [4, 0, 1, 6, 7, 5, 3, 2] = out1660 := by decide +kernel

def out1661 : List Schedule := []

theorem checked1661 : fastSearch 7 10 [0, 4, 6, 1, 7, 5, 3, 2] = out1661 := by decide +kernel

def out1662 : List Schedule := []

theorem checked1662 : fastSearch 7 10 [4, 0, 6, 1, 7, 5, 3, 2] = out1662 := by decide +kernel

theorem next1663 : fastNext 7 [0, 4, 1, 6, 2, 3, 5, 7] = [[[0, 4], [1, 6], [2], [3], [5], [7]], [[0, 4], [1], [6], [2, 3], [5], [7]], [[0], [4], [1, 6], [2, 3], [5], [7]], [[0, 4], [1], [6], [2], [3, 5], [7]], [[0], [4], [1, 6], [2], [3, 5], [7]], [[0], [4], [1], [6], [2, 3, 5], [7]], [[0, 4], [1, 6], [2, 3, 5], [7]], [[0, 4], [1, 6], [2, 3], [5, 7]], [[0, 4], [1, 6], [2], [3, 5, 7]], [[0, 4], [1], [6], [2, 3, 5, 7]], [[0], [4], [1, 6], [2, 3, 5, 7]], [[0, 4], [1, 6], [2, 3, 5, 7]]] := by decide +kernel

def out1664 : List Schedule := []

theorem checked1664 : fastSearch 7 10 [0, 4, 6, 2, 1, 5, 3, 7] = out1664 := by decide +kernel

def out1665 : List Schedule := []

theorem checked1665 : fastSearch 7 10 [0, 4, 6, 2, 1, 5, 7, 3] = out1665 := by decide +kernel

theorem next1666 : fastNext 7 [0, 4, 1, 2, 6, 5, 3, 7] = [[[0, 4], [1, 2], [6], [5], [3], [7]], [[0, 4], [1], [2, 6], [5], [3], [7]], [[0], [4], [1, 2, 6], [5], [3], [7]], [[0], [4], [1, 2, 6], [5], [3, 7]]] := by decide +kernel

def out1667 : List Schedule := []

theorem checked1667 : fastSearch 7 10 [4, 1, 0, 6, 2, 5, 3, 7] = out1667 := by decide +kernel

def out1668 : List Schedule := []

theorem checked1668 : fastSearch 7 10 [0, 6, 4, 1, 2, 5, 3, 7] = out1668 := by decide +kernel

def out1669 : List Schedule := []

theorem checked1669 : fastSearch 7 10 [1, 0, 4, 6, 5, 2, 3, 7] = out1669 := by decide +kernel

def out1670 : List Schedule := []

theorem checked1670 : fastSearch 7 10 [0, 4, 1, 6, 5, 2, 3, 7] = out1670 := by decide +kernel

def out1671 : List Schedule := []

theorem checked1671 : fastSearch 7 10 [0, 1, 6, 4, 5, 2, 3, 7] = out1671 := by decide +kernel

def out1672 : List Schedule := []

theorem checked1672 : fastSearch 7 10 [4, 1, 0, 6, 2, 5, 7, 3] = out1672 := by decide +kernel

def out1673 : List Schedule := []

theorem checked1673 : fastSearch 7 10 [0, 6, 4, 1, 2, 5, 7, 3] = out1673 := by decide +kernel

def out1674 : List Schedule := []

theorem checked1674 : fastSearch 7 10 [6, 4, 1, 0, 2, 5, 7, 3] = out1674 := by decide +kernel

def out1675 : List Schedule := []

theorem checked1675 : fastSearch 7 10 [1, 0, 6, 4, 5, 2, 7, 3] = out1675 := by decide +kernel

def out1676 : List Schedule := []

theorem checked1676 : fastSearch 7 10 [6, 4, 1, 0, 5, 2, 7, 3] = out1676 := by decide +kernel

theorem next1677 : fastNext 7 [0, 1, 4, 6, 2, 5, 3, 7] = [[[0, 1, 4], [6], [2], [5], [3], [7]], [[0, 1], [4, 6], [2], [5], [3], [7]], [[0], [1, 4, 6], [2], [5], [3], [7]], [[0, 1], [4], [6], [2, 5], [3], [7]], [[0], [1, 4], [6], [2, 5], [3], [7]], [[0], [1], [4, 6], [2, 5], [3], [7]], [[0, 1, 4], [6], [2], [5], [3, 7]], [[0], [1, 4, 6], [2], [5], [3, 7]], [[0, 1, 4, 6], [2], [5], [3, 7]], [[0, 1], [4, 6], [2, 5], [3, 7]], [[0, 1, 4, 6], [2, 5], [3, 7]]] := by decide +kernel

def out1678 : List Schedule := []

theorem checked1678 : fastSearch 7 11 [4, 1, 0, 6, 2, 5, 3, 7] = out1678 := by decide +kernel

def out1679 : List Schedule := []

theorem checked1679 : fastSearch 7 11 [4, 1, 0, 2, 6, 3, 7, 5] = out1679 := by decide +kernel

end MarkedDeterminantCoverage7
