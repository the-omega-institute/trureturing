/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction82
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction82.checked1640
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1640 : List Schedule := []

theorem checked1640 : fastSearch 7 9 [4, 6, 0, 2, 1, 7, 5, 3] = out1640 := by decide +kernel

def out1641 : List Schedule := []

theorem checked1641 : fastSearch 7 9 [4, 6, 0, 1, 7, 5, 3, 2] = out1641 := by decide +kernel

def out1642 : List Schedule := []

theorem checked1642 : fastSearch 7 9 [4, 0, 6, 7, 5, 3, 2, 1] = out1642 := by decide +kernel

def out1643 : List Schedule := []

theorem checked1643 : fastSearch 7 9 [4, 6, 0, 7, 5, 3, 2, 1] = out1643 := by decide +kernel

theorem next1644 : fastNext 7 [4, 0, 6, 1, 2, 3, 5, 7] = [[[4], [0, 6], [1, 2], [3], [5], [7]], [[4], [0, 6], [1], [2, 3], [5], [7]], [[4], [0], [6], [1, 2, 3], [5], [7]], [[4], [0, 6], [1], [2], [3, 5], [7]], [[4], [0], [6], [1, 2], [3, 5], [7]], [[4], [0], [6], [1], [2, 3, 5], [7]], [[4], [0], [6], [1, 2, 3], [5, 7]], [[4], [0, 6], [1, 2], [3, 5, 7]], [[4], [0, 6], [1], [2, 3, 5, 7]], [[4], [0], [6], [1, 2, 3, 5, 7]], [[4], [0, 6], [1, 2, 3, 5, 7]]] := by decide +kernel

def out1645 : List Schedule := []

theorem checked1645 : fastSearch 7 10 [4, 0, 1, 6, 3, 2, 5, 7] = out1645 := by decide +kernel

def out1646 : List Schedule := []

theorem checked1646 : fastSearch 7 10 [0, 4, 6, 1, 3, 2, 5, 7] = out1646 := by decide +kernel

def out1647 : List Schedule := []

theorem checked1647 : fastSearch 7 10 [4, 0, 1, 6, 2, 5, 3, 7] = out1647 := by decide +kernel

def out1648 : List Schedule := []

theorem checked1648 : fastSearch 7 9 [6, 4, 0, 1, 2, 5, 3, 7] = out1648 := by decide +kernel

def out1649 : List Schedule := []

theorem checked1649 : fastSearch 7 9 [0, 6, 4, 2, 1, 5, 3, 7] = out1649 := by decide +kernel

def out1650 : List Schedule := []

theorem checked1650 : fastSearch 7 9 [4, 0, 6, 1, 5, 2, 3, 7] = out1650 := by decide +kernel

def out1651 : List Schedule := []

theorem checked1651 : fastSearch 7 9 [0, 6, 4, 1, 5, 2, 3, 7] = out1651 := by decide +kernel

def out1652 : List Schedule := []

theorem checked1652 : fastSearch 7 9 [6, 4, 0, 5, 2, 1, 3, 7] = out1652 := by decide +kernel

def out1653 : List Schedule := []

theorem checked1653 : fastSearch 7 9 [6, 4, 0, 1, 2, 5, 7, 3] = out1653 := by decide +kernel

def out1654 : List Schedule := []

theorem checked1654 : fastSearch 7 9 [6, 4, 0, 5, 2, 1, 7, 3] = out1654 := by decide +kernel

theorem next1655 : fastNext 7 [0, 4, 6, 1, 2, 5, 3, 7] = [[[0, 4, 6], [1], [2], [5], [3], [7]], [[0, 4], [6], [1, 2], [5], [3], [7]], [[0], [4, 6], [1, 2], [5], [3], [7]], [[0, 4], [6], [1], [2, 5], [3], [7]], [[0], [4, 6], [1], [2, 5], [3], [7]], [[0], [4], [6], [1, 2, 5], [3], [7]], [[0, 4, 6], [1, 2, 5], [3], [7]], [[0, 4, 6], [1], [2], [5], [3, 7]], [[0], [4], [6], [1, 2, 5], [3, 7]], [[0, 4, 6], [1, 2, 5], [3, 7]]] := by decide +kernel

def out1656 : List Schedule := []

theorem checked1656 : fastSearch 7 10 [0, 4, 1, 6, 5, 3, 2, 7] = out1656 := by decide +kernel

def out1657 : List Schedule := []

theorem checked1657 : fastSearch 7 10 [4, 0, 6, 1, 5, 3, 2, 7] = out1657 := by decide +kernel

def out1658 : List Schedule := []

theorem checked1658 : fastSearch 7 10 [4, 0, 6, 1, 3, 2, 7, 5] = out1658 := by decide +kernel

def out1659 : List Schedule := []

theorem checked1659 : fastSearch 7 10 [4, 0, 6, 1, 2, 7, 5, 3] = out1659 := by decide +kernel

end MarkedDeterminantCoverage7
