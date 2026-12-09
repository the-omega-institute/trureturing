/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction84
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction84.checked1680
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1680 : List Schedule := []

theorem checked1680 : fastSearch 0 10 [5, 1, 0, 7, 2, 6, 4, 3] = out1680 := by decide +kernel

theorem next1681 : fastNext 0 [0, 1, 5, 2, 7, 3, 4, 6] = [[[0], [1, 5], [2, 7], [3], [4], [6]], [[0], [1, 5], [2], [7], [3, 4], [6]], [[0], [1], [5], [2, 7], [3, 4], [6]], [[0, 1, 5], [2, 7], [3, 4], [6]], [[0], [1, 5], [2], [7], [3], [4, 6]], [[0], [1], [5], [2, 7], [3], [4, 6]], [[0, 1, 5], [2, 7], [3], [4, 6]], [[0], [1], [5], [2], [7], [3, 4, 6]], [[0, 1], [5], [2], [7], [3, 4, 6]], [[0, 1, 5], [2], [7], [3, 4, 6]], [[0], [1, 5], [2, 7], [3, 4, 6]], [[0, 1, 5], [2, 7], [3, 4, 6]]] := by decide +kernel

def out1682 : List Schedule := []

theorem checked1682 : fastSearch 0 11 [5, 2, 1, 0, 7, 3, 4, 6] = out1682 := by decide +kernel

def out1683 : List Schedule := []

theorem checked1683 : fastSearch 0 10 [0, 1, 5, 7, 3, 2, 6, 4] = out1683 := by decide +kernel

def out1684 : List Schedule := []

theorem checked1684 : fastSearch 0 10 [1, 0, 5, 7, 3, 2, 6, 4] = out1684 := by decide +kernel

def out1685 : List Schedule := []

theorem checked1685 : fastSearch 0 10 [5, 1, 0, 7, 3, 2, 6, 4] = out1685 := by decide +kernel

theorem next1686 : fastNext 0 [0, 1, 5, 2, 3, 7, 6, 4] = [[[0], [1, 5], [2, 3], [7], [6], [4]], [[0], [1, 5], [2], [3, 7], [6], [4]], [[0], [1], [5], [2, 3, 7], [6], [4]], [[0, 1], [5], [2, 3, 7], [6], [4]], [[0, 1, 5], [2, 3, 7], [6], [4]]] := by decide +kernel

def out1687 : List Schedule := []

theorem checked1687 : fastSearch 0 11 [5, 2, 1, 0, 3, 7, 6, 4] = out1687 := by decide +kernel

def out1688 : List Schedule := []

theorem checked1688 : fastSearch 0 10 [0, 5, 2, 1, 7, 3, 6, 4] = out1688 := by decide +kernel

def out1689 : List Schedule := []

theorem checked1689 : fastSearch 0 10 [0, 1, 7, 5, 2, 3, 6, 4] = out1689 := by decide +kernel

def out1690 : List Schedule := []

theorem checked1690 : fastSearch 0 10 [1, 0, 7, 5, 2, 3, 6, 4] = out1690 := by decide +kernel

def out1691 : List Schedule := []

theorem checked1691 : fastSearch 0 10 [7, 5, 2, 1, 0, 3, 6, 4] = out1691 := by decide +kernel

def out1692 : List Schedule := []

theorem checked1692 : fastSearch 0 10 [0, 2, 1, 5, 7, 6, 3, 4] = out1692 := by decide +kernel

def out1693 : List Schedule := []

theorem checked1693 : fastSearch 0 10 [0, 1, 5, 2, 7, 6, 3, 4] = out1693 := by decide +kernel

def out1694 : List Schedule := []

theorem checked1694 : fastSearch 0 10 [5, 2, 1, 0, 7, 6, 3, 4] = out1694 := by decide +kernel

def out1695 : List Schedule := []

theorem checked1695 : fastSearch 0 10 [0, 1, 2, 7, 5, 6, 3, 4] = out1695 := by decide +kernel

def out1696 : List Schedule := []

theorem checked1696 : fastSearch 0 10 [2, 1, 0, 7, 5, 6, 3, 4] = out1696 := by decide +kernel

def out1697 : List Schedule := []

theorem checked1697 : fastSearch 0 10 [7, 5, 2, 1, 0, 6, 3, 4] = out1697 := by decide +kernel

theorem next1698 : fastNext 0 [0, 1, 2, 5, 7, 3, 6, 4] = [[[0], [1, 2, 5], [7], [3], [6], [4]], [[0], [1, 2], [5, 7], [3], [6], [4]], [[0], [1], [2, 5, 7], [3], [6], [4]], [[0, 1], [2, 5, 7], [3], [6], [4]], [[0, 1, 2, 5, 7], [3], [6], [4]], [[0], [1, 2], [5], [7], [3, 6], [4]], [[0], [1], [2, 5], [7], [3, 6], [4]], [[0, 1, 2, 5], [7], [3, 6], [4]], [[0], [1], [2], [5, 7], [3, 6], [4]], [[0, 1, 2], [5, 7], [3, 6], [4]], [[0, 1, 2, 5, 7], [3, 6], [4]]] := by decide +kernel

def out1699 : List Schedule := []

theorem checked1699 : fastSearch 0 11 [2, 1, 0, 5, 7, 3, 6, 4] = out1699 := by decide +kernel

end MarkedDeterminantCoverage0
