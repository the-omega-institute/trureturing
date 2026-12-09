/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction80
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction80.checked1600
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1600 : List Schedule := []

theorem checked1600 : fastSearch 7 10 [0, 6, 2, 4, 1, 5, 3, 7] = out1600 := by decide +kernel

def out1601 : List Schedule := []

theorem checked1601 : fastSearch 7 10 [0, 2, 6, 4, 5, 3, 1, 7] = out1601 := by decide +kernel

def out1602 : List Schedule := []

theorem checked1602 : fastSearch 7 10 [6, 2, 0, 4, 5, 3, 1, 7] = out1602 := by decide +kernel

def out1603 : List Schedule := []

theorem checked1603 : fastSearch 7 10 [6, 2, 0, 4, 1, 3, 7, 5] = out1603 := by decide +kernel

def out1604 : List Schedule := []

theorem checked1604 : fastSearch 7 10 [6, 2, 0, 4, 1, 7, 5, 3] = out1604 := by decide +kernel

def out1605 : List Schedule := []

theorem checked1605 : fastSearch 7 10 [2, 0, 6, 4, 7, 5, 3, 1] = out1605 := by decide +kernel

def out1606 : List Schedule := []

theorem checked1606 : fastSearch 7 10 [0, 6, 2, 4, 7, 5, 3, 1] = out1606 := by decide +kernel

def out1607 : List Schedule := []

theorem checked1607 : fastSearch 7 10 [6, 2, 0, 4, 7, 5, 3, 1] = out1607 := by decide +kernel

theorem next1608 : fastNext 7 [0, 2, 6, 4, 1, 3, 5, 7] = [[[0, 2, 6], [4], [1], [3], [5], [7]], [[0, 2], [6], [4], [1, 3], [5], [7]], [[0], [2, 6], [4], [1, 3], [5], [7]], [[0, 2], [6], [4], [1], [3, 5], [7]], [[0], [2, 6], [4], [1], [3, 5], [7]], [[0], [2], [6], [4], [1, 3, 5], [7]], [[0, 2, 6], [4], [1, 3, 5], [7]], [[0, 2, 6], [4], [1], [3], [5, 7]], [[0, 2, 6], [4], [1], [3, 5, 7]], [[0, 2], [6], [4], [1, 3, 5, 7]], [[0], [2, 6], [4], [1, 3, 5, 7]], [[0, 2, 6], [4], [1, 3, 5, 7]]] := by decide +kernel

def out1609 : List Schedule := []

theorem checked1609 : fastSearch 7 11 [2, 0, 1, 4, 6, 5, 3, 7] = out1609 := by decide +kernel

def out1610 : List Schedule := []

theorem checked1610 : fastSearch 7 10 [4, 2, 0, 1, 6, 5, 3, 7] = out1610 := by decide +kernel

def out1611 : List Schedule := []

theorem checked1611 : fastSearch 7 10 [4, 2, 0, 1, 6, 5, 7, 3] = out1611 := by decide +kernel

theorem next1612 : fastNext 7 [0, 2, 4, 1, 6, 5, 3, 7] = [[[0, 2, 4], [1], [6], [5], [3], [7]], [[0, 2], [4], [1, 6], [5], [3], [7]], [[0], [2, 4], [1, 6], [5], [3], [7]], [[0, 2, 4], [1], [6], [5], [3, 7]]] := by decide +kernel

def out1613 : List Schedule := []

theorem checked1613 : fastSearch 7 11 [0, 2, 1, 6, 4, 5, 3, 7] = out1613 := by decide +kernel

def out1614 : List Schedule := []

theorem checked1614 : fastSearch 7 11 [2, 0, 6, 4, 1, 5, 3, 7] = out1614 := by decide +kernel

def out1615 : List Schedule := []

theorem checked1615 : fastSearch 7 11 [0, 2, 6, 4, 1, 3, 7, 5] = out1615 := by decide +kernel

def out1616 : List Schedule := []

theorem checked1616 : fastSearch 7 11 [2, 0, 4, 1, 6, 7, 5, 3] = out1616 := by decide +kernel

def out1617 : List Schedule := []

theorem checked1617 : fastSearch 7 11 [2, 0, 1, 6, 4, 7, 5, 3] = out1617 := by decide +kernel

def out1618 : List Schedule := []

theorem checked1618 : fastSearch 7 11 [0, 2, 6, 4, 1, 7, 5, 3] = out1618 := by decide +kernel

def out1619 : List Schedule := []

theorem checked1619 : fastSearch 7 11 [2, 0, 6, 4, 1, 7, 5, 3] = out1619 := by decide +kernel

end MarkedDeterminantCoverage7
