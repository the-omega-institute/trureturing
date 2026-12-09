/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction84
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction84.checked1680
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1680 : List Schedule := []

theorem checked1680 : fastSearch 7 11 [4, 1, 0, 2, 6, 7, 5, 3] = out1680 := by decide +kernel

def out1681 : List Schedule := []

theorem checked1681 : fastSearch 7 11 [1, 0, 4, 6, 2, 7, 5, 3] = out1681 := by decide +kernel

def out1682 : List Schedule := []

theorem checked1682 : fastSearch 7 11 [0, 4, 1, 6, 2, 7, 5, 3] = out1682 := by decide +kernel

def out1683 : List Schedule := []

theorem checked1683 : fastSearch 7 11 [4, 1, 0, 6, 2, 7, 5, 3] = out1683 := by decide +kernel

theorem next1684 : fastNext 7 [0, 1, 4, 2, 6, 3, 5, 7] = [[[0, 1, 4], [2], [6], [3], [5], [7]], [[0, 1], [4], [2, 6], [3], [5], [7]], [[0], [1, 4], [2, 6], [3], [5], [7]], [[0, 1], [4], [2], [6], [3, 5], [7]], [[0], [1, 4], [2], [6], [3, 5], [7]], [[0], [1], [4], [2, 6], [3, 5], [7]], [[0, 1, 4], [2, 6], [3, 5], [7]], [[0, 1, 4], [2], [6], [3], [5, 7]], [[0, 1, 4], [2], [6], [3, 5, 7]], [[0, 1], [4], [2, 6], [3, 5, 7]], [[0], [1, 4], [2, 6], [3, 5, 7]], [[0, 1, 4], [2, 6], [3, 5, 7]]] := by decide +kernel

def out1685 : List Schedule := []

theorem checked1685 : fastSearch 7 12 [2, 1, 0, 4, 3, 6, 7, 5] = out1685 := by decide +kernel

def out1686 : List Schedule := []

theorem checked1686 : fastSearch 7 12 [0, 4, 2, 1, 3, 6, 7, 5] = out1686 := by decide +kernel

def out1687 : List Schedule := []

theorem checked1687 : fastSearch 7 12 [4, 2, 1, 0, 3, 6, 7, 5] = out1687 := by decide +kernel

def out1688 : List Schedule := []

theorem checked1688 : fastSearch 7 12 [1, 0, 4, 2, 6, 3, 7, 5] = out1688 := by decide +kernel

def out1689 : List Schedule := []

theorem checked1689 : fastSearch 7 12 [4, 2, 1, 0, 6, 3, 7, 5] = out1689 := by decide +kernel

theorem next1690 : fastNext 7 [0, 1, 2, 4, 3, 6, 5, 7] = [[[0, 1, 2], [4], [3], [6], [5], [7]], [[0, 1], [2, 4], [3], [6], [5], [7]], [[0], [1, 2, 4], [3], [6], [5], [7]], [[0, 1], [2], [4], [3, 6], [5], [7]], [[0], [1, 2], [4], [3, 6], [5], [7]], [[0], [1], [2, 4], [3, 6], [5], [7]], [[0, 1, 2], [4], [3], [6], [5, 7]], [[0], [1, 2, 4], [3], [6], [5, 7]], [[0, 1, 2, 4], [3], [6], [5, 7]], [[0, 1], [2, 4], [3, 6], [5, 7]], [[0, 1, 2, 4], [3, 6], [5, 7]]] := by decide +kernel

def out1691 : List Schedule := []

theorem checked1691 : fastSearch 7 11 [2, 4, 1, 6, 0, 3, 5, 7] = out1691 := by decide +kernel

def out1692 : List Schedule := []

theorem checked1692 : fastSearch 7 11 [2, 4, 1, 0, 6, 5, 3, 7] = out1692 := by decide +kernel

def out1693 : List Schedule := []

theorem checked1693 : fastSearch 7 11 [2, 1, 4, 6, 0, 5, 3, 7] = out1693 := by decide +kernel

def out1694 : List Schedule := []

theorem checked1694 : fastSearch 7 11 [2, 4, 1, 6, 0, 7, 5, 3] = out1694 := by decide +kernel

theorem next1695 : fastNext 7 [2, 1, 4, 0, 6, 3, 5, 7] = [[[2], [1, 4], [0, 6], [3], [5], [7]], [[2], [1, 4], [0], [6], [3, 5], [7]], [[2], [1], [4], [0, 6], [3, 5], [7]], [[2], [1, 4], [0, 6], [3, 5, 7]]] := by decide +kernel

theorem next1696 : fastNext 7 [2, 1, 0, 4, 3, 6, 5, 7] = [[[2], [1], [0, 4], [3, 6], [5], [7]]] := by decide +kernel

def out1697 : List Schedule := []

theorem checked1697 : fastSearch 7 11 [4, 1, 3, 0, 6, 2, 5, 7] = out1697 := by decide +kernel

def out1698 : List Schedule := []

theorem checked1698 : fastSearch 7 11 [4, 1, 0, 6, 3, 2, 5, 7] = out1698 := by decide +kernel

def out1699 : List Schedule := []

theorem checked1699 : fastSearch 7 11 [1, 4, 6, 3, 0, 2, 5, 7] = out1699 := by decide +kernel

end MarkedDeterminantCoverage7
