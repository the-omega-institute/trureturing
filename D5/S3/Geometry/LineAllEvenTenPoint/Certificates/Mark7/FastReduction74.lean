/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction74
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction74.checked1480
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1480 : List Schedule := []

theorem checked1480 : fastSearch 7 10 [4, 3, 0, 1, 6, 2, 5, 7] = out1480 := by decide +kernel

def out1481 : List Schedule := []

theorem checked1481 : fastSearch 7 9 [3, 6, 4, 0, 1, 2, 5, 7] = out1481 := by decide +kernel

def out1482 : List Schedule := []

theorem checked1482 : fastSearch 7 9 [3, 4, 0, 6, 2, 1, 5, 7] = out1482 := by decide +kernel

def out1483 : List Schedule := []

theorem checked1483 : fastSearch 7 9 [3, 0, 6, 4, 2, 1, 5, 7] = out1483 := by decide +kernel

def out1484 : List Schedule := []

theorem checked1484 : fastSearch 7 9 [3, 0, 6, 4, 1, 5, 2, 7] = out1484 := by decide +kernel

def out1485 : List Schedule := []

theorem checked1485 : fastSearch 7 9 [3, 0, 4, 6, 5, 2, 1, 7] = out1485 := by decide +kernel

def out1486 : List Schedule := []

theorem checked1486 : fastSearch 7 9 [3, 6, 4, 0, 5, 2, 1, 7] = out1486 := by decide +kernel

def out1487 : List Schedule := []

theorem checked1487 : fastSearch 7 9 [3, 6, 4, 0, 1, 2, 7, 5] = out1487 := by decide +kernel

def out1488 : List Schedule := []

theorem checked1488 : fastSearch 7 9 [3, 6, 4, 0, 1, 7, 5, 2] = out1488 := by decide +kernel

def out1489 : List Schedule := []

theorem checked1489 : fastSearch 7 9 [3, 4, 0, 6, 7, 5, 2, 1] = out1489 := by decide +kernel

def out1490 : List Schedule := []

theorem checked1490 : fastSearch 7 9 [3, 0, 6, 4, 7, 5, 2, 1] = out1490 := by decide +kernel

def out1491 : List Schedule := []

theorem checked1491 : fastSearch 7 9 [3, 6, 4, 0, 7, 5, 2, 1] = out1491 := by decide +kernel

theorem next1492 : fastNext 7 [3, 0, 4, 6, 1, 2, 5, 7] = [[[3], [0, 4, 6], [1], [2], [5], [7]], [[3], [0, 4], [6], [1, 2], [5], [7]], [[3], [0], [4, 6], [1, 2], [5], [7]], [[3], [0, 4], [6], [1], [2, 5], [7]], [[3], [0], [4, 6], [1], [2, 5], [7]], [[3], [0], [4], [6], [1, 2, 5], [7]], [[3], [0, 4, 6], [1, 2, 5], [7]], [[3], [0, 4, 6], [1], [2], [5, 7]], [[3], [0, 4, 6], [1], [2, 5, 7]], [[3], [0, 4], [6], [1, 2, 5, 7]], [[3], [0], [4, 6], [1, 2, 5, 7]], [[3], [0, 4, 6], [1, 2, 5, 7]]] := by decide +kernel

def out1493 : List Schedule := []

theorem checked1493 : fastSearch 7 10 [0, 4, 3, 6, 1, 2, 5, 7] = out1493 := by decide +kernel

def out1494 : List Schedule := []

theorem checked1494 : fastSearch 7 10 [0, 4, 3, 1, 6, 5, 2, 7] = out1494 := by decide +kernel

def out1495 : List Schedule := []

theorem checked1495 : fastSearch 7 9 [4, 3, 0, 6, 1, 5, 2, 7] = out1495 := by decide +kernel

def out1496 : List Schedule := []

theorem checked1496 : fastSearch 7 9 [0, 6, 4, 3, 1, 5, 2, 7] = out1496 := by decide +kernel

def out1497 : List Schedule := []

theorem checked1497 : fastSearch 7 9 [3, 0, 4, 6, 5, 1, 2, 7] = out1497 := by decide +kernel

def out1498 : List Schedule := []

theorem checked1498 : fastSearch 7 9 [0, 4, 3, 6, 5, 1, 2, 7] = out1498 := by decide +kernel

def out1499 : List Schedule := []

theorem checked1499 : fastSearch 7 9 [0, 3, 6, 4, 5, 1, 2, 7] = out1499 := by decide +kernel

end MarkedDeterminantCoverage7
