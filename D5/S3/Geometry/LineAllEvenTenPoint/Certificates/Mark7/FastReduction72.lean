/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction72
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction72.checked1440
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1440 : List Schedule := []

theorem checked1440 : fastSearch 7 10 [2, 0, 6, 4, 1, 5, 3, 7] = out1440 := by decide +kernel

def out1441 : List Schedule := []

theorem checked1441 : fastSearch 7 10 [2, 6, 0, 4, 1, 7, 5, 3] = out1441 := by decide +kernel

theorem next1442 : fastNext 7 [2, 0, 6, 1, 4, 3, 5, 7] = [[[2], [0, 6], [1, 4], [3], [5], [7]], [[2], [0, 6], [1], [4], [3, 5], [7]], [[2], [0], [6], [1, 4], [3, 5], [7]], [[2], [0, 6], [1, 4], [3, 5, 7]]] := by decide +kernel

def out1443 : List Schedule := []

theorem checked1443 : fastSearch 7 11 [0, 2, 6, 1, 4, 5, 3, 7] = out1443 := by decide +kernel

def out1444 : List Schedule := []

theorem checked1444 : fastSearch 7 11 [2, 0, 6, 1, 4, 7, 5, 3] = out1444 := by decide +kernel

theorem next1445 : fastNext 7 [0, 2, 1, 6, 4, 3, 5, 7] = [[[0, 2], [1, 6], [4], [3], [5], [7]], [[0, 2], [1], [6], [4], [3, 5], [7]], [[0], [2], [1, 6], [4], [3, 5], [7]], [[0, 2], [1, 6], [4], [3, 5, 7]]] := by decide +kernel

def out1446 : List Schedule := []

theorem checked1446 : fastSearch 7 12 [0, 2, 4, 3, 1, 6, 7, 5] = out1446 := by decide +kernel

def out1447 : List Schedule := []

theorem checked1447 : fastSearch 7 12 [2, 0, 3, 1, 6, 4, 7, 5] = out1447 := by decide +kernel

def out1448 : List Schedule := []

theorem checked1448 : fastSearch 7 12 [0, 2, 1, 6, 4, 3, 7, 5] = out1448 := by decide +kernel

def out1449 : List Schedule := []

theorem checked1449 : fastSearch 7 12 [0, 2, 6, 4, 3, 1, 7, 5] = out1449 := by decide +kernel

def out1450 : List Schedule := []

theorem checked1450 : fastSearch 7 12 [2, 0, 6, 4, 3, 1, 7, 5] = out1450 := by decide +kernel

theorem next1451 : fastNext 7 [0, 2, 1, 3, 4, 6, 5, 7] = [[[0, 2], [1, 3], [4], [6], [5], [7]], [[0, 2], [1], [3, 4], [6], [5], [7]], [[0], [2], [1, 3, 4], [6], [5], [7]], [[0, 2], [1], [3], [4, 6], [5], [7]], [[0], [2], [1, 3], [4, 6], [5], [7]], [[0], [2], [1], [3, 4, 6], [5], [7]], [[0], [2], [1, 3, 4], [6], [5, 7]], [[0, 2], [1, 3], [4, 6], [5, 7]], [[0], [2], [1], [3, 4, 6], [5, 7]], [[0], [2], [1, 3, 4, 6], [5, 7]], [[0, 2], [1, 3, 4, 6], [5, 7]]] := by decide +kernel

def out1452 : List Schedule := []

theorem checked1452 : fastSearch 7 12 [3, 1, 0, 2, 4, 6, 5, 7] = out1452 := by decide +kernel

def out1453 : List Schedule := []

theorem checked1453 : fastSearch 7 10 [3, 4, 0, 2, 1, 6, 5, 7] = out1453 := by decide +kernel

def out1454 : List Schedule := []

theorem checked1454 : fastSearch 7 9 [4, 3, 1, 0, 6, 2, 5, 7] = out1454 := by decide +kernel

def out1455 : List Schedule := []

theorem checked1455 : fastSearch 7 9 [4, 3, 0, 6, 1, 2, 5, 7] = out1455 := by decide +kernel

def out1456 : List Schedule := []

theorem checked1456 : fastSearch 7 9 [3, 4, 6, 1, 0, 2, 5, 7] = out1456 := by decide +kernel

def out1457 : List Schedule := []

theorem checked1457 : fastSearch 7 9 [4, 3, 0, 1, 6, 5, 2, 7] = out1457 := by decide +kernel

def out1458 : List Schedule := []

theorem checked1458 : fastSearch 7 9 [3, 4, 1, 0, 6, 5, 2, 7] = out1458 := by decide +kernel

def out1459 : List Schedule := []

theorem checked1459 : fastSearch 7 9 [3, 4, 0, 6, 1, 5, 2, 7] = out1459 := by decide +kernel

end MarkedDeterminantCoverage7
