/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction73
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction73.checked1460
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1460 : List Schedule := []

theorem checked1460 : fastSearch 0 10 [0, 4, 5, 1, 3, 2, 7, 6] = out1460 := by decide +kernel

def out1461 : List Schedule := []

theorem checked1461 : fastSearch 0 9 [0, 5, 4, 2, 1, 7, 3, 6] = out1461 := by decide +kernel

def out1462 : List Schedule := []

theorem checked1462 : fastSearch 0 9 [0, 5, 4, 1, 7, 2, 3, 6] = out1462 := by decide +kernel

def out1463 : List Schedule := []

theorem checked1463 : fastSearch 0 9 [0, 4, 5, 7, 2, 1, 3, 6] = out1463 := by decide +kernel

def out1464 : List Schedule := []

theorem checked1464 : fastSearch 0 9 [4, 0, 5, 7, 2, 1, 3, 6] = out1464 := by decide +kernel

def out1465 : List Schedule := []

theorem checked1465 : fastSearch 0 9 [5, 4, 0, 7, 2, 1, 3, 6] = out1465 := by decide +kernel

def out1466 : List Schedule := []

theorem checked1466 : fastSearch 0 9 [0, 5, 4, 1, 2, 7, 6, 3] = out1466 := by decide +kernel

def out1467 : List Schedule := []

theorem checked1467 : fastSearch 0 9 [0, 4, 5, 2, 1, 7, 6, 3] = out1467 := by decide +kernel

def out1468 : List Schedule := []

theorem checked1468 : fastSearch 0 9 [5, 4, 0, 2, 1, 7, 6, 3] = out1468 := by decide +kernel

def out1469 : List Schedule := []

theorem checked1469 : fastSearch 0 9 [0, 4, 5, 1, 7, 2, 6, 3] = out1469 := by decide +kernel

def out1470 : List Schedule := []

theorem checked1470 : fastSearch 0 9 [5, 4, 0, 1, 7, 2, 6, 3] = out1470 := by decide +kernel

def out1471 : List Schedule := []

theorem checked1471 : fastSearch 0 9 [0, 5, 4, 7, 2, 1, 6, 3] = out1471 := by decide +kernel

def out1472 : List Schedule := []

theorem checked1472 : fastSearch 0 9 [5, 4, 0, 7, 2, 1, 6, 3] = out1472 := by decide +kernel

theorem next1473 : fastNext 0 [0, 4, 5, 1, 2, 7, 3, 6] = [[[0], [4, 5], [1, 2], [7], [3], [6]], [[0], [4, 5], [1], [2, 7], [3], [6]], [[0], [4], [5], [1, 2, 7], [3], [6]], [[0, 4], [5], [1, 2, 7], [3], [6]], [[0, 4, 5], [1, 2, 7], [3], [6]], [[0], [4, 5], [1], [2], [7], [3, 6]], [[0], [4], [5], [1, 2], [7], [3, 6]], [[0, 4, 5], [1, 2], [7], [3, 6]], [[0], [4], [5], [1], [2, 7], [3, 6]], [[0, 4, 5], [1], [2, 7], [3, 6]], [[0], [4, 5], [1, 2, 7], [3, 6]], [[0, 4, 5], [1, 2, 7], [3, 6]]] := by decide +kernel

def out1474 : List Schedule := []

theorem checked1474 : fastSearch 0 10 [4, 0, 1, 5, 7, 3, 2, 6] = out1474 := by decide +kernel

theorem next1475 : fastNext 0 [0, 4, 1, 5, 2, 3, 7, 6] = [[[0], [4], [1, 5], [2, 3], [7], [6]], [[0], [4], [1, 5], [2], [3, 7], [6]], [[0], [4], [1], [5], [2, 3, 7], [6]], [[0, 4], [1], [5], [2, 3, 7], [6]]] := by decide +kernel

def out1476 : List Schedule := []

theorem checked1476 : fastSearch 0 10 [0, 4, 5, 2, 1, 7, 3, 6] = out1476 := by decide +kernel

def out1477 : List Schedule := []

theorem checked1477 : fastSearch 0 10 [4, 0, 5, 2, 1, 7, 3, 6] = out1477 := by decide +kernel

def out1478 : List Schedule := []

theorem checked1478 : fastSearch 0 10 [0, 4, 1, 7, 5, 2, 3, 6] = out1478 := by decide +kernel

def out1479 : List Schedule := []

theorem checked1479 : fastSearch 0 10 [4, 0, 1, 7, 5, 2, 3, 6] = out1479 := by decide +kernel

end MarkedDeterminantCoverage0
