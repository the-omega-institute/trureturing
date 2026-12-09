/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction82
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction82.checked1640
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1640 : List Schedule := []

theorem checked1640 : fastSearch 0 10 [2, 0, 7, 5, 1, 3, 4, 6] = out1640 := by decide +kernel

def out1641 : List Schedule := []

theorem checked1641 : fastSearch 0 10 [0, 2, 1, 7, 5, 4, 3, 6] = out1641 := by decide +kernel

def out1642 : List Schedule := []

theorem checked1642 : fastSearch 0 10 [0, 2, 1, 7, 5, 3, 6, 4] = out1642 := by decide +kernel

def out1643 : List Schedule := []

theorem checked1643 : fastSearch 0 10 [0, 2, 1, 5, 7, 6, 4, 3] = out1643 := by decide +kernel

def out1644 : List Schedule := []

theorem checked1644 : fastSearch 0 10 [2, 0, 1, 5, 7, 6, 4, 3] = out1644 := by decide +kernel

def out1645 : List Schedule := []

theorem checked1645 : fastSearch 0 10 [0, 2, 7, 5, 1, 6, 4, 3] = out1645 := by decide +kernel

def out1646 : List Schedule := []

theorem checked1646 : fastSearch 0 10 [2, 0, 7, 5, 1, 6, 4, 3] = out1646 := by decide +kernel

theorem next1647 : fastNext 0 [0, 2, 1, 5, 7, 3, 4, 6] = [[[0], [2], [1, 5, 7], [3], [4], [6]], [[0, 2], [1, 5, 7], [3], [4], [6]], [[0], [2], [1, 5], [7], [3, 4], [6]], [[0], [2], [1], [5, 7], [3, 4], [6]], [[0], [2], [1, 5], [7], [3], [4, 6]], [[0], [2], [1], [5, 7], [3], [4, 6]], [[0], [2], [1], [5], [7], [3, 4, 6]], [[0, 2], [1], [5], [7], [3, 4, 6]], [[0], [2], [1, 5, 7], [3, 4, 6]], [[0, 2], [1, 5, 7], [3, 4, 6]]] := by decide +kernel

def out1648 : List Schedule := []

theorem checked1648 : fastSearch 0 9 [0, 5, 7, 1, 3, 2, 4, 6] = out1648 := by decide +kernel

def out1649 : List Schedule := []

theorem checked1649 : fastSearch 0 9 [0, 5, 7, 1, 2, 4, 3, 6] = out1649 := by decide +kernel

def out1650 : List Schedule := []

theorem checked1650 : fastSearch 0 9 [0, 5, 1, 7, 4, 3, 2, 6] = out1650 := by decide +kernel

def out1651 : List Schedule := []

theorem checked1651 : fastSearch 0 9 [5, 0, 1, 7, 4, 3, 2, 6] = out1651 := by decide +kernel

def out1652 : List Schedule := []

theorem checked1652 : fastSearch 0 9 [0, 5, 7, 1, 2, 3, 6, 4] = out1652 := by decide +kernel

def out1653 : List Schedule := []

theorem checked1653 : fastSearch 0 9 [5, 0, 7, 1, 3, 2, 6, 4] = out1653 := by decide +kernel

def out1654 : List Schedule := []

theorem checked1654 : fastSearch 0 9 [0, 5, 1, 7, 2, 6, 4, 3] = out1654 := by decide +kernel

def out1655 : List Schedule := []

theorem checked1655 : fastSearch 0 9 [5, 0, 1, 7, 2, 6, 4, 3] = out1655 := by decide +kernel

def out1656 : List Schedule := []

theorem checked1656 : fastSearch 0 9 [5, 0, 1, 7, 6, 4, 3, 2] = out1656 := by decide +kernel

def out1657 : List Schedule := []

theorem checked1657 : fastSearch 0 9 [5, 0, 7, 1, 6, 4, 3, 2] = out1657 := by decide +kernel

theorem next1658 : fastNext 0 [0, 5, 1, 7, 2, 3, 4, 6] = [[[0], [5], [1, 7], [2, 3], [4], [6]], [[0], [5], [1, 7], [2], [3, 4], [6]], [[0], [5], [1], [7], [2, 3, 4], [6]], [[0, 5], [1], [7], [2, 3, 4], [6]], [[0], [5], [1, 7], [2], [3], [4, 6]], [[0], [5], [1], [7], [2, 3], [4, 6]], [[0, 5], [1, 7], [2, 3], [4, 6]], [[0], [5], [1], [7], [2], [3, 4, 6]], [[0, 5], [1], [7], [2], [3, 4, 6]], [[0, 5], [1], [7], [2, 3, 4, 6]], [[0, 5], [1, 7], [2, 3, 4, 6]]] := by decide +kernel

def out1659 : List Schedule := []

theorem checked1659 : fastSearch 0 10 [0, 5, 1, 2, 7, 4, 3, 6] = out1659 := by decide +kernel

end MarkedDeterminantCoverage0
