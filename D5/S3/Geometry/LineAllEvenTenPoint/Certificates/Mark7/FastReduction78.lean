/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction78
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction78.checked1560
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1560 : List Schedule := []

theorem checked1560 : fastSearch 7 11 [1, 0, 6, 3, 4, 7, 5, 2] = out1560 := by decide +kernel

def out1561 : List Schedule := []

theorem checked1561 : fastSearch 7 11 [0, 6, 3, 1, 4, 7, 5, 2] = out1561 := by decide +kernel

def out1562 : List Schedule := []

theorem checked1562 : fastSearch 7 11 [6, 3, 1, 0, 4, 7, 5, 2] = out1562 := by decide +kernel

theorem next1563 : fastNext 7 [0, 1, 3, 6, 4, 2, 5, 7] = [[[0, 1, 3], [6], [4], [2], [5], [7]], [[0, 1], [3, 6], [4], [2], [5], [7]], [[0], [1, 3, 6], [4], [2], [5], [7]], [[0, 1], [3], [6], [4], [2, 5], [7]], [[0], [1, 3], [6], [4], [2, 5], [7]], [[0], [1], [3, 6], [4], [2, 5], [7]], [[0, 1, 3], [6], [4], [2], [5, 7]], [[0], [1, 3, 6], [4], [2], [5, 7]], [[0, 1, 3, 6], [4], [2], [5, 7]], [[0, 1, 3], [6], [4], [2, 5, 7]], [[0, 1], [3, 6], [4], [2, 5, 7]], [[0], [1, 3, 6], [4], [2, 5, 7]], [[0, 1, 3, 6], [4], [2, 5, 7]]] := by decide +kernel

def out1564 : List Schedule := []

theorem checked1564 : fastSearch 7 12 [3, 1, 0, 6, 4, 2, 5, 7] = out1564 := by decide +kernel

def out1565 : List Schedule := []

theorem checked1565 : fastSearch 7 12 [3, 1, 0, 2, 4, 6, 7, 5] = out1565 := by decide +kernel

def out1566 : List Schedule := []

theorem checked1566 : fastSearch 7 12 [0, 1, 3, 6, 4, 2, 7, 5] = out1566 := by decide +kernel

def out1567 : List Schedule := []

theorem checked1567 : fastSearch 7 12 [3, 1, 0, 6, 4, 2, 7, 5] = out1567 := by decide +kernel

theorem next1568 : fastNext 7 [0, 1, 3, 2, 4, 6, 5, 7] = [[[0, 1, 3], [2], [4], [6], [5], [7]], [[0, 1], [3], [2, 4], [6], [5], [7]], [[0], [1, 3], [2, 4], [6], [5], [7]], [[0, 1], [3], [2], [4, 6], [5], [7]], [[0], [1, 3], [2], [4, 6], [5], [7]], [[0], [1], [3], [2, 4, 6], [5], [7]], [[0, 1, 3], [2, 4, 6], [5], [7]], [[0, 1, 3], [2], [4], [6], [5, 7]], [[0], [1], [3], [2, 4, 6], [5, 7]], [[0, 1, 3], [2, 4, 6], [5, 7]]] := by decide +kernel

def out1569 : List Schedule := []

theorem checked1569 : fastSearch 7 11 [4, 0, 2, 3, 1, 6, 5, 7] = out1569 := by decide +kernel

def out1570 : List Schedule := []

theorem checked1570 : fastSearch 7 11 [4, 0, 2, 1, 6, 3, 5, 7] = out1570 := by decide +kernel

def out1571 : List Schedule := []

theorem checked1571 : fastSearch 7 11 [0, 4, 2, 6, 3, 1, 5, 7] = out1571 := by decide +kernel

def out1572 : List Schedule := []

theorem checked1572 : fastSearch 7 11 [0, 4, 2, 6, 3, 1, 7, 5] = out1572 := by decide +kernel

theorem next1573 : fastNext 7 [0, 4, 2, 1, 3, 6, 5, 7] = [[[0, 4], [2], [1, 3], [6], [5], [7]], [[0, 4], [2], [1], [3, 6], [5], [7]], [[0], [4], [2], [1, 3, 6], [5], [7]], [[0], [4], [2], [1, 3, 6], [5, 7]]] := by decide +kernel

def out1574 : List Schedule := []

theorem checked1574 : fastSearch 7 10 [4, 1, 2, 6, 0, 3, 5, 7] = out1574 := by decide +kernel

def out1575 : List Schedule := []

theorem checked1575 : fastSearch 7 10 [4, 1, 2, 0, 6, 5, 3, 7] = out1575 := by decide +kernel

def out1576 : List Schedule := []

theorem checked1576 : fastSearch 7 10 [1, 4, 2, 6, 0, 5, 3, 7] = out1576 := by decide +kernel

def out1577 : List Schedule := []

theorem checked1577 : fastSearch 7 10 [4, 1, 2, 6, 0, 7, 5, 3] = out1577 := by decide +kernel

theorem next1578 : fastNext 7 [1, 4, 2, 0, 6, 3, 5, 7] = [[[1, 4], [2], [0, 6], [3], [5], [7]], [[1, 4], [2], [0], [6], [3, 5], [7]], [[1], [4], [2], [0, 6], [3, 5], [7]], [[1, 4], [2], [0, 6], [3, 5, 7]]] := by decide +kernel

def out1579 : List Schedule := []

theorem checked1579 : fastSearch 7 10 [2, 1, 6, 0, 4, 3, 5, 7] = out1579 := by decide +kernel

end MarkedDeterminantCoverage7
