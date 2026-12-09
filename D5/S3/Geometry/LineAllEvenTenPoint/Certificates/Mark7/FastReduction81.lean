/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction81
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction81.next1620
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next1620 : fastNext 7 [0, 2, 1, 4, 6, 3, 5, 7] = [[[0, 2], [1, 4], [6], [3], [5], [7]], [[0, 2], [1], [4, 6], [3], [5], [7]], [[0], [2], [1, 4, 6], [3], [5], [7]], [[0, 2], [1], [4], [6], [3, 5], [7]], [[0], [2], [1, 4], [6], [3, 5], [7]], [[0], [2], [1], [4, 6], [3, 5], [7]], [[0, 2], [1, 4, 6], [3, 5], [7]], [[0], [2], [1, 4, 6], [3], [5, 7]], [[0, 2], [1, 4], [6], [3, 5, 7]], [[0, 2], [1], [4, 6], [3, 5, 7]], [[0], [2], [1, 4, 6], [3, 5, 7]], [[0, 2], [1, 4, 6], [3, 5, 7]]] := by decide +kernel

def out1621 : List Schedule := []

theorem checked1621 : fastSearch 7 11 [4, 1, 0, 2, 6, 3, 5, 7] = out1621 := by decide +kernel

def out1622 : List Schedule := []

theorem checked1622 : fastSearch 7 10 [1, 6, 4, 0, 2, 3, 5, 7] = out1622 := by decide +kernel

def out1623 : List Schedule := []

theorem checked1623 : fastSearch 7 10 [1, 0, 6, 4, 3, 2, 5, 7] = out1623 := by decide +kernel

def out1624 : List Schedule := []

theorem checked1624 : fastSearch 7 10 [1, 0, 6, 4, 2, 5, 3, 7] = out1624 := by decide +kernel

def out1625 : List Schedule := []

theorem checked1625 : fastSearch 7 10 [1, 0, 4, 6, 5, 3, 2, 7] = out1625 := by decide +kernel

def out1626 : List Schedule := []

theorem checked1626 : fastSearch 7 10 [1, 6, 4, 0, 5, 3, 2, 7] = out1626 := by decide +kernel

def out1627 : List Schedule := []

theorem checked1627 : fastSearch 7 10 [1, 6, 4, 0, 2, 3, 7, 5] = out1627 := by decide +kernel

def out1628 : List Schedule := []

theorem checked1628 : fastSearch 7 10 [1, 6, 4, 0, 2, 7, 5, 3] = out1628 := by decide +kernel

def out1629 : List Schedule := []

theorem checked1629 : fastSearch 7 10 [1, 4, 0, 6, 7, 5, 3, 2] = out1629 := by decide +kernel

def out1630 : List Schedule := []

theorem checked1630 : fastSearch 7 10 [1, 0, 6, 4, 7, 5, 3, 2] = out1630 := by decide +kernel

def out1631 : List Schedule := []

theorem checked1631 : fastSearch 7 10 [1, 6, 4, 0, 7, 5, 3, 2] = out1631 := by decide +kernel

theorem next1632 : fastNext 7 [1, 0, 4, 6, 2, 3, 5, 7] = [[[1], [0, 4, 6], [2], [3], [5], [7]], [[1], [0, 4], [6], [2, 3], [5], [7]], [[1], [0], [4, 6], [2, 3], [5], [7]], [[1], [0, 4], [6], [2], [3, 5], [7]], [[1], [0], [4, 6], [2], [3, 5], [7]], [[1], [0], [4], [6], [2, 3, 5], [7]], [[1], [0, 4, 6], [2, 3, 5], [7]], [[1], [0, 4, 6], [2], [3], [5, 7]], [[1], [0, 4, 6], [2], [3, 5, 7]], [[1], [0, 4], [6], [2, 3, 5, 7]], [[1], [0], [4, 6], [2, 3, 5, 7]], [[1], [0, 4, 6], [2, 3, 5, 7]]] := by decide +kernel

def out1633 : List Schedule := []

theorem checked1633 : fastSearch 7 9 [4, 6, 0, 2, 1, 3, 5, 7] = out1633 := by decide +kernel

def out1634 : List Schedule := []

theorem checked1634 : fastSearch 7 9 [4, 6, 0, 1, 3, 2, 5, 7] = out1634 := by decide +kernel

def out1635 : List Schedule := []

theorem checked1635 : fastSearch 7 9 [4, 0, 6, 3, 2, 1, 5, 7] = out1635 := by decide +kernel

def out1636 : List Schedule := []

theorem checked1636 : fastSearch 7 9 [4, 6, 0, 1, 2, 5, 3, 7] = out1636 := by decide +kernel

def out1637 : List Schedule := []

theorem checked1637 : fastSearch 7 9 [4, 0, 6, 2, 1, 5, 3, 7] = out1637 := by decide +kernel

def out1638 : List Schedule := []

theorem checked1638 : fastSearch 7 9 [4, 0, 6, 1, 5, 3, 2, 7] = out1638 := by decide +kernel

def out1639 : List Schedule := []

theorem checked1639 : fastSearch 7 9 [4, 0, 6, 3, 2, 1, 7, 5] = out1639 := by decide +kernel

end MarkedDeterminantCoverage7
