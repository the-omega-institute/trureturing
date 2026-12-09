/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction79
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction79.checked1580
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1580 : List Schedule := []

theorem checked1580 : fastSearch 0 12 [2, 1, 0, 4, 7, 5, 3, 6] = out1580 := by decide +kernel

def out1581 : List Schedule := []

theorem checked1581 : fastSearch 0 12 [0, 4, 2, 1, 7, 5, 3, 6] = out1581 := by decide +kernel

def out1582 : List Schedule := []

theorem checked1582 : fastSearch 0 12 [4, 2, 1, 0, 7, 5, 3, 6] = out1582 := by decide +kernel

theorem next1583 : fastNext 0 [0, 1, 2, 4, 3, 5, 7, 6] = [[[0], [1, 2, 4], [3], [5], [7], [6]], [[0], [1, 2], [4], [3, 5], [7], [6]], [[0], [1], [2, 4], [3, 5], [7], [6]], [[0, 1, 2, 4], [3, 5], [7], [6]], [[0], [1, 2], [4], [3], [5, 7], [6]], [[0], [1], [2, 4], [3], [5, 7], [6]], [[0, 1, 2, 4], [3], [5, 7], [6]], [[0], [1], [2], [4], [3, 5, 7], [6]], [[0, 1], [2], [4], [3, 5, 7], [6]], [[0, 1, 2], [4], [3, 5, 7], [6]], [[0], [1, 2, 4], [3, 5, 7], [6]], [[0, 1, 2, 4], [3, 5, 7], [6]]] := by decide +kernel

def out1584 : List Schedule := []

theorem checked1584 : fastSearch 0 13 [2, 1, 0, 4, 3, 5, 7, 6] = out1584 := by decide +kernel

def out1585 : List Schedule := []

theorem checked1585 : fastSearch 0 13 [4, 3, 2, 1, 0, 5, 7, 6] = out1585 := by decide +kernel

def out1586 : List Schedule := []

theorem checked1586 : fastSearch 0 11 [0, 5, 1, 3, 4, 2, 7, 6] = out1586 := by decide +kernel

def out1587 : List Schedule := []

theorem checked1587 : fastSearch 0 11 [0, 5, 1, 3, 2, 7, 4, 6] = out1587 := by decide +kernel

def out1588 : List Schedule := []

theorem checked1588 : fastSearch 0 11 [0, 1, 5, 3, 7, 4, 2, 6] = out1588 := by decide +kernel

def out1589 : List Schedule := []

theorem checked1589 : fastSearch 0 11 [1, 0, 5, 3, 7, 4, 2, 6] = out1589 := by decide +kernel

def out1590 : List Schedule := []

theorem checked1590 : fastSearch 0 11 [5, 1, 0, 3, 7, 4, 2, 6] = out1590 := by decide +kernel

theorem next1591 : fastNext 0 [0, 1, 5, 3, 2, 4, 7, 6] = [[[0], [1, 5], [3], [2, 4], [7], [6]], [[0], [1, 5], [3], [2], [4, 7], [6]], [[0], [1], [5], [3], [2, 4, 7], [6]], [[0, 1], [5], [3], [2, 4, 7], [6]], [[0, 1, 5], [3], [2, 4, 7], [6]]] := by decide +kernel

def out1592 : List Schedule := []

theorem checked1592 : fastSearch 0 12 [1, 0, 5, 3, 2, 4, 7, 6] = out1592 := by decide +kernel

def out1593 : List Schedule := []

theorem checked1593 : fastSearch 0 12 [5, 3, 2, 1, 0, 4, 7, 6] = out1593 := by decide +kernel

def out1594 : List Schedule := []

theorem checked1594 : fastSearch 0 10 [0, 5, 2, 3, 7, 1, 4, 6] = out1594 := by decide +kernel

def out1595 : List Schedule := []

theorem checked1595 : fastSearch 0 10 [0, 5, 2, 3, 1, 7, 6, 4] = out1595 := by decide +kernel

def out1596 : List Schedule := []

theorem checked1596 : fastSearch 0 10 [0, 2, 5, 3, 7, 1, 6, 4] = out1596 := by decide +kernel

def out1597 : List Schedule := []

theorem checked1597 : fastSearch 0 10 [5, 2, 0, 3, 7, 1, 6, 4] = out1597 := by decide +kernel

theorem next1598 : fastNext 0 [0, 2, 5, 3, 1, 7, 4, 6] = [[[0], [2, 5], [3], [1, 7], [4], [6]], [[0], [2, 5], [3], [1], [7], [4, 6]], [[0], [2], [5], [3], [1, 7], [4, 6]], [[0, 2, 5], [3], [1, 7], [4, 6]]] := by decide +kernel

def out1599 : List Schedule := []

theorem checked1599 : fastSearch 0 11 [2, 0, 5, 3, 1, 7, 4, 6] = out1599 := by decide +kernel

end MarkedDeterminantCoverage0
