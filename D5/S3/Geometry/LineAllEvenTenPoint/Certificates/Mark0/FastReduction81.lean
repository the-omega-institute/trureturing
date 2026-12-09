/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction81
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction81.checked1620
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1620 : List Schedule := []

theorem checked1620 : fastSearch 0 10 [0, 1, 3, 7, 5, 6, 4, 2] = out1620 := by decide +kernel

def out1621 : List Schedule := []

theorem checked1621 : fastSearch 0 10 [1, 0, 3, 7, 5, 6, 4, 2] = out1621 := by decide +kernel

def out1622 : List Schedule := []

theorem checked1622 : fastSearch 0 10 [3, 1, 0, 7, 5, 6, 4, 2] = out1622 := by decide +kernel

def out1623 : List Schedule := []

theorem checked1623 : fastSearch 0 10 [0, 7, 3, 1, 5, 6, 4, 2] = out1623 := by decide +kernel

def out1624 : List Schedule := []

theorem checked1624 : fastSearch 0 10 [7, 3, 1, 0, 5, 6, 4, 2] = out1624 := by decide +kernel

theorem next1625 : fastNext 0 [0, 1, 3, 7, 5, 2, 4, 6] = [[[0], [1, 3, 7], [5], [2], [4], [6]], [[0], [1, 3], [7], [5], [2, 4], [6]], [[0], [1], [3, 7], [5], [2, 4], [6]], [[0, 1, 3, 7], [5], [2, 4], [6]], [[0], [1, 3], [7], [5], [2], [4, 6]], [[0], [1], [3, 7], [5], [2], [4, 6]], [[0, 1, 3, 7], [5], [2], [4, 6]], [[0], [1], [3], [7], [5], [2, 4, 6]], [[0, 1], [3], [7], [5], [2, 4, 6]], [[0, 1, 3], [7], [5], [2, 4, 6]], [[0], [1, 3, 7], [5], [2, 4, 6]], [[0, 1, 3, 7], [5], [2, 4, 6]]] := by decide +kernel

def out1626 : List Schedule := []

theorem checked1626 : fastSearch 0 11 [1, 0, 3, 7, 5, 2, 4, 6] = out1626 := by decide +kernel

def out1627 : List Schedule := []

theorem checked1627 : fastSearch 0 11 [3, 1, 0, 7, 5, 2, 4, 6] = out1627 := by decide +kernel

def out1628 : List Schedule := []

theorem checked1628 : fastSearch 0 11 [0, 3, 1, 2, 5, 7, 6, 4] = out1628 := by decide +kernel

def out1629 : List Schedule := []

theorem checked1629 : fastSearch 0 10 [0, 5, 3, 1, 2, 7, 6, 4] = out1629 := by decide +kernel

def out1630 : List Schedule := []

theorem checked1630 : fastSearch 0 10 [5, 3, 1, 0, 7, 2, 6, 4] = out1630 := by decide +kernel

theorem next1631 : fastNext 0 [0, 1, 3, 5, 2, 7, 6, 4] = [[[0], [1, 3, 5], [2], [7], [6], [4]], [[0], [1, 3], [5], [2, 7], [6], [4]], [[0], [1], [3, 5], [2, 7], [6], [4]], [[0, 1, 3, 5], [2, 7], [6], [4]]] := by decide +kernel

def out1632 : List Schedule := []

theorem checked1632 : fastSearch 0 11 [3, 1, 0, 5, 2, 7, 6, 4] = out1632 := by decide +kernel

def out1633 : List Schedule := []

theorem checked1633 : fastSearch 0 11 [0, 1, 3, 2, 7, 5, 6, 4] = out1633 := by decide +kernel

def out1634 : List Schedule := []

theorem checked1634 : fastSearch 0 11 [3, 1, 0, 2, 7, 5, 6, 4] = out1634 := by decide +kernel

def out1635 : List Schedule := []

theorem checked1635 : fastSearch 0 11 [0, 3, 1, 7, 5, 2, 6, 4] = out1635 := by decide +kernel

theorem next1636 : fastNext 0 [0, 1, 3, 2, 5, 7, 4, 6] = [[[0], [1, 3], [2, 5], [7], [4], [6]], [[0], [1, 3], [2], [5, 7], [4], [6]], [[0], [1], [3], [2, 5, 7], [4], [6]], [[0, 1], [3], [2, 5, 7], [4], [6]], [[0, 1, 3], [2, 5, 7], [4], [6]], [[0], [1, 3], [2], [5], [7], [4, 6]], [[0], [1], [3], [2, 5], [7], [4, 6]], [[0, 1, 3], [2, 5], [7], [4, 6]], [[0], [1], [3], [2], [5, 7], [4, 6]], [[0, 1, 3], [2], [5, 7], [4, 6]], [[0], [1, 3], [2, 5, 7], [4, 6]], [[0, 1, 3], [2, 5, 7], [4, 6]]] := by decide +kernel

def out1637 : List Schedule := []

theorem checked1637 : fastSearch 0 12 [3, 2, 1, 0, 5, 7, 4, 6] = out1637 := by decide +kernel

def out1638 : List Schedule := []

theorem checked1638 : fastSearch 0 11 [0, 5, 2, 1, 3, 7, 4, 6] = out1638 := by decide +kernel

def out1639 : List Schedule := []

theorem checked1639 : fastSearch 0 10 [0, 2, 7, 5, 1, 3, 4, 6] = out1639 := by decide +kernel

end MarkedDeterminantCoverage0
