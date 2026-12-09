/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction73
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction73.checked1460
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1460 : List Schedule := []

theorem checked1460 : fastSearch 7 9 [4, 3, 6, 1, 0, 5, 2, 7] = out1460 := by decide +kernel

def out1461 : List Schedule := []

theorem checked1461 : fastSearch 7 9 [3, 4, 6, 1, 0, 2, 7, 5] = out1461 := by decide +kernel

def out1462 : List Schedule := []

theorem checked1462 : fastSearch 7 9 [4, 3, 1, 0, 6, 7, 5, 2] = out1462 := by decide +kernel

def out1463 : List Schedule := []

theorem checked1463 : fastSearch 7 9 [4, 3, 0, 6, 1, 7, 5, 2] = out1463 := by decide +kernel

def out1464 : List Schedule := []

theorem checked1464 : fastSearch 7 9 [3, 4, 6, 1, 0, 7, 5, 2] = out1464 := by decide +kernel

def out1465 : List Schedule := []

theorem checked1465 : fastSearch 7 9 [4, 3, 6, 1, 0, 7, 5, 2] = out1465 := by decide +kernel

theorem next1466 : fastNext 7 [3, 4, 0, 1, 6, 2, 5, 7] = [[[3, 4], [0, 1], [6], [2], [5], [7]], [[3, 4], [0], [1, 6], [2], [5], [7]], [[3], [4], [0, 1, 6], [2], [5], [7]], [[3, 4], [0], [1], [6], [2, 5], [7]], [[3], [4], [0, 1], [6], [2, 5], [7]], [[3], [4], [0], [1, 6], [2, 5], [7]], [[3, 4], [0, 1, 6], [2, 5], [7]], [[3], [4], [0, 1, 6], [2], [5, 7]], [[3, 4], [0, 1], [6], [2, 5, 7]], [[3, 4], [0], [1, 6], [2, 5, 7]], [[3], [4], [0, 1, 6], [2, 5, 7]], [[3, 4], [0, 1, 6], [2, 5, 7]]] := by decide +kernel

def out1467 : List Schedule := []

theorem checked1467 : fastSearch 7 10 [3, 0, 4, 6, 2, 1, 7, 5] = out1467 := by decide +kernel

theorem next1468 : fastNext 7 [3, 0, 4, 1, 2, 6, 5, 7] = [[[3], [0, 4], [1, 2], [6], [5], [7]], [[3], [0, 4], [1], [2, 6], [5], [7]], [[3], [0], [4], [1, 2, 6], [5], [7]], [[3], [0], [4], [1, 2, 6], [5, 7]]] := by decide +kernel

def out1469 : List Schedule := []

theorem checked1469 : fastSearch 7 10 [3, 4, 1, 0, 6, 2, 5, 7] = out1469 := by decide +kernel

def out1470 : List Schedule := []

theorem checked1470 : fastSearch 7 10 [3, 0, 6, 4, 1, 2, 5, 7] = out1470 := by decide +kernel

def out1471 : List Schedule := []

theorem checked1471 : fastSearch 7 10 [3, 0, 4, 1, 6, 5, 2, 7] = out1471 := by decide +kernel

def out1472 : List Schedule := []

theorem checked1472 : fastSearch 7 10 [3, 0, 1, 6, 4, 5, 2, 7] = out1472 := by decide +kernel

def out1473 : List Schedule := []

theorem checked1473 : fastSearch 7 10 [3, 4, 1, 0, 6, 2, 7, 5] = out1473 := by decide +kernel

def out1474 : List Schedule := []

theorem checked1474 : fastSearch 7 10 [3, 0, 6, 4, 1, 2, 7, 5] = out1474 := by decide +kernel

def out1475 : List Schedule := []

theorem checked1475 : fastSearch 7 10 [3, 6, 4, 1, 0, 2, 7, 5] = out1475 := by decide +kernel

def out1476 : List Schedule := []

theorem checked1476 : fastSearch 7 10 [3, 4, 1, 0, 6, 7, 5, 2] = out1476 := by decide +kernel

def out1477 : List Schedule := []

theorem checked1477 : fastSearch 7 10 [3, 0, 6, 4, 1, 7, 5, 2] = out1477 := by decide +kernel

def out1478 : List Schedule := []

theorem checked1478 : fastSearch 7 10 [3, 6, 4, 1, 0, 7, 5, 2] = out1478 := by decide +kernel

theorem next1479 : fastNext 7 [3, 0, 1, 4, 6, 2, 5, 7] = [[[3], [0, 1, 4], [6], [2], [5], [7]], [[3], [0, 1], [4, 6], [2], [5], [7]], [[3], [0], [1, 4, 6], [2], [5], [7]], [[3], [0, 1], [4], [6], [2, 5], [7]], [[3], [0], [1, 4], [6], [2, 5], [7]], [[3], [0], [1], [4, 6], [2, 5], [7]], [[3], [0, 1, 4], [6], [2], [5, 7]], [[3], [0], [1, 4, 6], [2], [5, 7]], [[3], [0, 1, 4, 6], [2], [5, 7]], [[3], [0, 1, 4], [6], [2, 5, 7]], [[3], [0, 1], [4, 6], [2, 5, 7]], [[3], [0], [1, 4, 6], [2, 5, 7]], [[3], [0, 1, 4, 6], [2, 5, 7]]] := by decide +kernel

end MarkedDeterminantCoverage7
