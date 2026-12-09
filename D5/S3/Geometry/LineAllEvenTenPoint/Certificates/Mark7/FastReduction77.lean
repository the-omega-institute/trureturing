/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction77
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction77.checked1540
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1540 : List Schedule := []

theorem checked1540 : fastSearch 7 10 [0, 3, 6, 1, 5, 2, 4, 7] = out1540 := by decide +kernel

def out1541 : List Schedule := []

theorem checked1541 : fastSearch 7 10 [3, 0, 6, 1, 5, 2, 7, 4] = out1541 := by decide +kernel

theorem next1542 : fastNext 7 [0, 3, 1, 6, 2, 5, 4, 7] = [[[0, 3], [1, 6], [2], [5], [4], [7]], [[0, 3], [1], [6], [2, 5], [4], [7]], [[0], [3], [1, 6], [2, 5], [4], [7]], [[0, 3], [1, 6], [2, 5], [4, 7]]] := by decide +kernel

def out1543 : List Schedule := []

theorem checked1543 : fastSearch 7 11 [3, 0, 6, 2, 1, 5, 4, 7] = out1543 := by decide +kernel

def out1544 : List Schedule := []

theorem checked1544 : fastSearch 7 11 [0, 3, 6, 2, 1, 4, 7, 5] = out1544 := by decide +kernel

def out1545 : List Schedule := []

theorem checked1545 : fastSearch 7 11 [3, 0, 2, 1, 6, 7, 5, 4] = out1545 := by decide +kernel

def out1546 : List Schedule := []

theorem checked1546 : fastSearch 7 11 [3, 0, 1, 6, 2, 7, 5, 4] = out1546 := by decide +kernel

def out1547 : List Schedule := []

theorem checked1547 : fastSearch 7 11 [0, 3, 6, 2, 1, 7, 5, 4] = out1547 := by decide +kernel

def out1548 : List Schedule := []

theorem checked1548 : fastSearch 7 11 [3, 0, 6, 2, 1, 7, 5, 4] = out1548 := by decide +kernel

theorem next1549 : fastNext 7 [0, 3, 1, 2, 6, 4, 5, 7] = [[[0, 3], [1, 2], [6], [4], [5], [7]], [[0, 3], [1], [2, 6], [4], [5], [7]], [[0], [3], [1, 2, 6], [4], [5], [7]], [[0, 3], [1], [2], [6], [4, 5], [7]], [[0], [3], [1, 2], [6], [4, 5], [7]], [[0], [3], [1], [2, 6], [4, 5], [7]], [[0, 3], [1, 2, 6], [4, 5], [7]], [[0], [3], [1, 2, 6], [4], [5, 7]], [[0, 3], [1, 2], [6], [4, 5, 7]], [[0, 3], [1], [2, 6], [4, 5, 7]], [[0], [3], [1, 2, 6], [4, 5, 7]], [[0, 3], [1, 2, 6], [4, 5, 7]]] := by decide +kernel

def out1550 : List Schedule := []

theorem checked1550 : fastSearch 7 11 [3, 1, 0, 6, 4, 2, 5, 7] = out1550 := by decide +kernel

def out1551 : List Schedule := []

theorem checked1551 : fastSearch 7 11 [1, 0, 6, 3, 4, 2, 5, 7] = out1551 := by decide +kernel

def out1552 : List Schedule := []

theorem checked1552 : fastSearch 7 11 [0, 6, 3, 1, 4, 2, 5, 7] = out1552 := by decide +kernel

def out1553 : List Schedule := []

theorem checked1553 : fastSearch 7 11 [1, 0, 3, 6, 4, 5, 2, 7] = out1553 := by decide +kernel

def out1554 : List Schedule := []

theorem checked1554 : fastSearch 7 11 [0, 3, 1, 6, 4, 5, 2, 7] = out1554 := by decide +kernel

def out1555 : List Schedule := []

theorem checked1555 : fastSearch 7 11 [0, 1, 6, 3, 4, 5, 2, 7] = out1555 := by decide +kernel

def out1556 : List Schedule := []

theorem checked1556 : fastSearch 7 11 [3, 1, 0, 6, 4, 2, 7, 5] = out1556 := by decide +kernel

def out1557 : List Schedule := []

theorem checked1557 : fastSearch 7 11 [0, 6, 3, 1, 4, 2, 7, 5] = out1557 := by decide +kernel

def out1558 : List Schedule := []

theorem checked1558 : fastSearch 7 11 [6, 3, 1, 0, 4, 2, 7, 5] = out1558 := by decide +kernel

def out1559 : List Schedule := []

theorem checked1559 : fastSearch 7 11 [3, 1, 0, 6, 4, 7, 5, 2] = out1559 := by decide +kernel

end MarkedDeterminantCoverage7
