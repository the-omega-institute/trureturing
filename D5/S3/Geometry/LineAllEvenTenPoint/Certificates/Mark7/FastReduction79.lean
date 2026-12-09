/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction79
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction79.checked1580
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1580 : List Schedule := []

theorem checked1580 : fastSearch 7 10 [2, 1, 0, 6, 4, 5, 3, 7] = out1580 := by decide +kernel

def out1581 : List Schedule := []

theorem checked1581 : fastSearch 7 10 [1, 2, 6, 0, 4, 5, 3, 7] = out1581 := by decide +kernel

def out1582 : List Schedule := []

theorem checked1582 : fastSearch 7 10 [2, 1, 6, 0, 4, 7, 5, 3] = out1582 := by decide +kernel

theorem next1583 : fastNext 7 [1, 2, 0, 6, 4, 3, 5, 7] = [[[1, 2], [0, 6], [4], [3], [5], [7]], [[1, 2], [0], [6], [4], [3, 5], [7]], [[1], [2], [0, 6], [4], [3, 5], [7]], [[1, 2], [0, 6], [4], [3, 5, 7]]] := by decide +kernel

def out1584 : List Schedule := []

theorem checked1584 : fastSearch 7 11 [1, 0, 6, 4, 2, 3, 5, 7] = out1584 := by decide +kernel

def out1585 : List Schedule := []

theorem checked1585 : fastSearch 7 11 [1, 2, 0, 4, 6, 5, 3, 7] = out1585 := by decide +kernel

def out1586 : List Schedule := []

theorem checked1586 : fastSearch 7 11 [1, 0, 4, 2, 6, 5, 3, 7] = out1586 := by decide +kernel

def out1587 : List Schedule := []

theorem checked1587 : fastSearch 7 11 [1, 0, 2, 6, 4, 5, 3, 7] = out1587 := by decide +kernel

def out1588 : List Schedule := []

theorem checked1588 : fastSearch 7 11 [1, 4, 2, 0, 6, 3, 7, 5] = out1588 := by decide +kernel

def out1589 : List Schedule := []

theorem checked1589 : fastSearch 7 11 [1, 0, 6, 4, 2, 3, 7, 5] = out1589 := by decide +kernel

def out1590 : List Schedule := []

theorem checked1590 : fastSearch 7 11 [1, 6, 4, 2, 0, 3, 7, 5] = out1590 := by decide +kernel

def out1591 : List Schedule := []

theorem checked1591 : fastSearch 7 11 [1, 4, 2, 0, 6, 7, 5, 3] = out1591 := by decide +kernel

def out1592 : List Schedule := []

theorem checked1592 : fastSearch 7 11 [1, 2, 0, 6, 4, 7, 5, 3] = out1592 := by decide +kernel

def out1593 : List Schedule := []

theorem checked1593 : fastSearch 7 11 [1, 0, 6, 4, 2, 7, 5, 3] = out1593 := by decide +kernel

def out1594 : List Schedule := []

theorem checked1594 : fastSearch 7 11 [1, 6, 4, 2, 0, 7, 5, 3] = out1594 := by decide +kernel

theorem next1595 : fastNext 7 [1, 0, 2, 4, 6, 3, 5, 7] = [[[1], [0, 2, 4], [6], [3], [5], [7]], [[1], [0, 2], [4, 6], [3], [5], [7]], [[1], [0], [2, 4, 6], [3], [5], [7]], [[1], [0, 2], [4], [6], [3, 5], [7]], [[1], [0], [2, 4], [6], [3, 5], [7]], [[1], [0], [2], [4, 6], [3, 5], [7]], [[1], [0, 2, 4], [6], [3], [5, 7]], [[1], [0], [2, 4, 6], [3], [5, 7]], [[1], [0, 2, 4, 6], [3], [5, 7]], [[1], [0, 2, 4], [6], [3, 5, 7]], [[1], [0, 2], [4, 6], [3, 5, 7]], [[1], [0], [2, 4, 6], [3, 5, 7]], [[1], [0, 2, 4, 6], [3, 5, 7]]] := by decide +kernel

def out1596 : List Schedule := []

theorem checked1596 : fastSearch 7 11 [2, 0, 1, 6, 4, 3, 5, 7] = out1596 := by decide +kernel

def out1597 : List Schedule := []

theorem checked1597 : fastSearch 7 10 [6, 2, 0, 4, 1, 3, 5, 7] = out1597 := by decide +kernel

def out1598 : List Schedule := []

theorem checked1598 : fastSearch 7 10 [2, 0, 6, 4, 3, 1, 5, 7] = out1598 := by decide +kernel

def out1599 : List Schedule := []

theorem checked1599 : fastSearch 7 10 [0, 6, 2, 4, 3, 1, 5, 7] = out1599 := by decide +kernel

end MarkedDeterminantCoverage7
