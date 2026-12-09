/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction77
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction77.checked1540
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1540 : List Schedule := []

theorem checked1540 : fastSearch 0 10 [0, 1, 4, 7, 3, 6, 5, 2] = out1540 := by decide +kernel

def out1541 : List Schedule := []

theorem checked1541 : fastSearch 0 10 [1, 0, 4, 7, 3, 6, 5, 2] = out1541 := by decide +kernel

def out1542 : List Schedule := []

theorem checked1542 : fastSearch 0 10 [0, 7, 4, 1, 3, 6, 5, 2] = out1542 := by decide +kernel

def out1543 : List Schedule := []

theorem checked1543 : fastSearch 0 10 [7, 4, 1, 0, 3, 6, 5, 2] = out1543 := by decide +kernel

theorem next1544 : fastNext 0 [0, 1, 4, 7, 3, 2, 5, 6] = [[[0], [1, 4, 7], [3], [2], [5], [6]], [[0], [1, 4], [7], [3], [2, 5], [6]], [[0], [1], [4, 7], [3], [2, 5], [6]], [[0, 1, 4, 7], [3], [2, 5], [6]], [[0], [1, 4], [7], [3], [2], [5, 6]], [[0], [1], [4, 7], [3], [2], [5, 6]], [[0, 1, 4, 7], [3], [2], [5, 6]], [[0], [1], [4], [7], [3], [2, 5, 6]], [[0, 1], [4], [7], [3], [2, 5, 6]], [[0, 1, 4], [7], [3], [2, 5, 6]], [[0], [1, 4, 7], [3], [2, 5, 6]], [[0, 1, 4, 7], [3], [2, 5, 6]]] := by decide +kernel

def out1545 : List Schedule := []

theorem checked1545 : fastSearch 0 11 [1, 0, 4, 7, 3, 2, 5, 6] = out1545 := by decide +kernel

def out1546 : List Schedule := []

theorem checked1546 : fastSearch 0 11 [4, 1, 0, 7, 3, 2, 5, 6] = out1546 := by decide +kernel

def out1547 : List Schedule := []

theorem checked1547 : fastSearch 0 9 [0, 7, 4, 1, 2, 6, 3, 5] = out1547 := by decide +kernel

def out1548 : List Schedule := []

theorem checked1548 : fastSearch 0 9 [0, 4, 1, 7, 6, 2, 3, 5] = out1548 := by decide +kernel

def out1549 : List Schedule := []

theorem checked1549 : fastSearch 0 9 [0, 1, 7, 4, 6, 2, 3, 5] = out1549 := by decide +kernel

def out1550 : List Schedule := []

theorem checked1550 : fastSearch 0 9 [7, 4, 1, 0, 6, 2, 3, 5] = out1550 := by decide +kernel

def out1551 : List Schedule := []

theorem checked1551 : fastSearch 0 9 [0, 4, 1, 7, 2, 6, 5, 3] = out1551 := by decide +kernel

def out1552 : List Schedule := []

theorem checked1552 : fastSearch 0 9 [0, 1, 7, 4, 2, 6, 5, 3] = out1552 := by decide +kernel

def out1553 : List Schedule := []

theorem checked1553 : fastSearch 0 9 [7, 4, 1, 0, 2, 6, 5, 3] = out1553 := by decide +kernel

def out1554 : List Schedule := []

theorem checked1554 : fastSearch 0 9 [0, 1, 4, 7, 6, 2, 5, 3] = out1554 := by decide +kernel

def out1555 : List Schedule := []

theorem checked1555 : fastSearch 0 9 [4, 1, 0, 7, 6, 2, 5, 3] = out1555 := by decide +kernel

def out1556 : List Schedule := []

theorem checked1556 : fastSearch 0 9 [1, 0, 7, 4, 6, 2, 5, 3] = out1556 := by decide +kernel

def out1557 : List Schedule := []

theorem checked1557 : fastSearch 0 9 [0, 7, 4, 1, 6, 2, 5, 3] = out1557 := by decide +kernel

def out1558 : List Schedule := []

theorem checked1558 : fastSearch 0 9 [7, 4, 1, 0, 6, 2, 5, 3] = out1558 := by decide +kernel

theorem next1559 : fastNext 0 [0, 1, 4, 7, 2, 6, 3, 5] = [[[0], [1, 4, 7], [2], [6], [3], [5]], [[0], [1, 4], [7], [2, 6], [3], [5]], [[0], [1], [4, 7], [2, 6], [3], [5]], [[0, 1, 4, 7], [2, 6], [3], [5]], [[0], [1, 4], [7], [2], [6], [3, 5]], [[0], [1], [4, 7], [2], [6], [3, 5]], [[0, 1, 4, 7], [2], [6], [3, 5]], [[0], [1], [4], [7], [2, 6], [3, 5]], [[0, 1, 4], [7], [2, 6], [3, 5]], [[0, 1], [4, 7], [2, 6], [3, 5]], [[0], [1, 4, 7], [2, 6], [3, 5]], [[0, 1, 4, 7], [2, 6], [3, 5]]] := by decide +kernel

end MarkedDeterminantCoverage0
