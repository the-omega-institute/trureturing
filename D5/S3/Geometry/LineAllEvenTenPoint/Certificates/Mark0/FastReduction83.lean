/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction83
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction83.checked1660
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1660 : List Schedule := []

theorem checked1660 : fastSearch 0 10 [0, 1, 5, 7, 2, 4, 3, 6] = out1660 := by decide +kernel

def out1661 : List Schedule := []

theorem checked1661 : fastSearch 0 10 [5, 1, 0, 7, 2, 4, 3, 6] = out1661 := by decide +kernel

def out1662 : List Schedule := []

theorem checked1662 : fastSearch 0 10 [0, 5, 1, 2, 7, 3, 6, 4] = out1662 := by decide +kernel

def out1663 : List Schedule := []

theorem checked1663 : fastSearch 0 9 [0, 7, 5, 1, 2, 3, 6, 4] = out1663 := by decide +kernel

def out1664 : List Schedule := []

theorem checked1664 : fastSearch 0 9 [0, 1, 7, 5, 3, 2, 6, 4] = out1664 := by decide +kernel

def out1665 : List Schedule := []

theorem checked1665 : fastSearch 0 9 [7, 5, 1, 0, 3, 2, 6, 4] = out1665 := by decide +kernel

def out1666 : List Schedule := []

theorem checked1666 : fastSearch 0 9 [0, 5, 1, 7, 2, 6, 3, 4] = out1666 := by decide +kernel

def out1667 : List Schedule := []

theorem checked1667 : fastSearch 0 9 [0, 1, 7, 5, 2, 6, 3, 4] = out1667 := by decide +kernel

def out1668 : List Schedule := []

theorem checked1668 : fastSearch 0 9 [7, 5, 1, 0, 2, 6, 3, 4] = out1668 := by decide +kernel

def out1669 : List Schedule := []

theorem checked1669 : fastSearch 0 9 [0, 1, 5, 7, 6, 3, 2, 4] = out1669 := by decide +kernel

def out1670 : List Schedule := []

theorem checked1670 : fastSearch 0 9 [1, 0, 5, 7, 6, 3, 2, 4] = out1670 := by decide +kernel

def out1671 : List Schedule := []

theorem checked1671 : fastSearch 0 9 [5, 1, 0, 7, 6, 3, 2, 4] = out1671 := by decide +kernel

def out1672 : List Schedule := []

theorem checked1672 : fastSearch 0 9 [0, 7, 5, 1, 6, 3, 2, 4] = out1672 := by decide +kernel

def out1673 : List Schedule := []

theorem checked1673 : fastSearch 0 9 [7, 5, 1, 0, 6, 3, 2, 4] = out1673 := by decide +kernel

theorem next1674 : fastNext 0 [0, 1, 5, 7, 2, 3, 6, 4] = [[[0], [1, 5, 7], [2], [3], [6], [4]], [[0], [1, 5], [7], [2, 3], [6], [4]], [[0], [1], [5, 7], [2, 3], [6], [4]], [[0, 1, 5, 7], [2, 3], [6], [4]], [[0], [1, 5], [7], [2], [3, 6], [4]], [[0], [1], [5, 7], [2], [3, 6], [4]], [[0, 1, 5, 7], [2], [3, 6], [4]], [[0], [1], [5], [7], [2, 3, 6], [4]], [[0, 1], [5], [7], [2, 3, 6], [4]], [[0, 1, 5], [7], [2, 3, 6], [4]], [[0], [1, 5, 7], [2, 3, 6], [4]], [[0, 1, 5, 7], [2, 3, 6], [4]]] := by decide +kernel

def out1675 : List Schedule := []

theorem checked1675 : fastSearch 0 10 [5, 1, 0, 7, 2, 3, 6, 4] = out1675 := by decide +kernel

def out1676 : List Schedule := []

theorem checked1676 : fastSearch 0 10 [0, 1, 5, 2, 7, 6, 4, 3] = out1676 := by decide +kernel

def out1677 : List Schedule := []

theorem checked1677 : fastSearch 0 10 [1, 0, 5, 2, 7, 6, 4, 3] = out1677 := by decide +kernel

def out1678 : List Schedule := []

theorem checked1678 : fastSearch 0 10 [5, 1, 0, 2, 7, 6, 4, 3] = out1678 := by decide +kernel

def out1679 : List Schedule := []

theorem checked1679 : fastSearch 0 10 [0, 5, 1, 7, 2, 6, 4, 3] = out1679 := by decide +kernel

end MarkedDeterminantCoverage0
