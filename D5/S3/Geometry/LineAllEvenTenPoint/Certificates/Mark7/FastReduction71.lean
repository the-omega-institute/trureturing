/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction71
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction71.checked1420
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1420 : List Schedule := []

theorem checked1420 : fastSearch 7 10 [3, 2, 0, 6, 1, 5, 4, 7] = out1420 := by decide +kernel

def out1421 : List Schedule := []

theorem checked1421 : fastSearch 7 10 [0, 6, 3, 2, 1, 5, 4, 7] = out1421 := by decide +kernel

def out1422 : List Schedule := []

theorem checked1422 : fastSearch 7 10 [2, 0, 3, 6, 5, 1, 4, 7] = out1422 := by decide +kernel

def out1423 : List Schedule := []

theorem checked1423 : fastSearch 7 10 [0, 3, 2, 6, 5, 1, 4, 7] = out1423 := by decide +kernel

def out1424 : List Schedule := []

theorem checked1424 : fastSearch 7 10 [0, 2, 6, 3, 5, 1, 4, 7] = out1424 := by decide +kernel

def out1425 : List Schedule := []

theorem checked1425 : fastSearch 7 10 [3, 2, 0, 6, 1, 5, 7, 4] = out1425 := by decide +kernel

def out1426 : List Schedule := []

theorem checked1426 : fastSearch 7 10 [0, 6, 3, 2, 1, 5, 7, 4] = out1426 := by decide +kernel

def out1427 : List Schedule := []

theorem checked1427 : fastSearch 7 10 [6, 3, 2, 0, 1, 5, 7, 4] = out1427 := by decide +kernel

def out1428 : List Schedule := []

theorem checked1428 : fastSearch 7 10 [2, 0, 6, 3, 5, 1, 7, 4] = out1428 := by decide +kernel

def out1429 : List Schedule := []

theorem checked1429 : fastSearch 7 10 [6, 3, 2, 0, 5, 1, 7, 4] = out1429 := by decide +kernel

theorem next1430 : fastNext 7 [0, 2, 3, 6, 1, 5, 4, 7] = [[[0, 2, 3], [6], [1], [5], [4], [7]], [[0, 2], [3, 6], [1], [5], [4], [7]], [[0], [2, 3, 6], [1], [5], [4], [7]], [[0, 2], [3], [6], [1, 5], [4], [7]], [[0], [2, 3], [6], [1, 5], [4], [7]], [[0], [2], [3, 6], [1, 5], [4], [7]], [[0, 2, 3], [6], [1], [5], [4, 7]], [[0], [2, 3, 6], [1], [5], [4, 7]], [[0, 2, 3, 6], [1], [5], [4, 7]], [[0, 2], [3, 6], [1, 5], [4, 7]], [[0, 2, 3, 6], [1, 5], [4, 7]]] := by decide +kernel

def out1431 : List Schedule := []

theorem checked1431 : fastSearch 7 11 [3, 2, 0, 6, 1, 5, 4, 7] = out1431 := by decide +kernel

def out1432 : List Schedule := []

theorem checked1432 : fastSearch 7 11 [3, 2, 0, 1, 6, 4, 7, 5] = out1432 := by decide +kernel

def out1433 : List Schedule := []

theorem checked1433 : fastSearch 7 11 [3, 2, 0, 1, 6, 7, 5, 4] = out1433 := by decide +kernel

def out1434 : List Schedule := []

theorem checked1434 : fastSearch 7 11 [2, 0, 3, 6, 1, 7, 5, 4] = out1434 := by decide +kernel

def out1435 : List Schedule := []

theorem checked1435 : fastSearch 7 11 [0, 3, 2, 6, 1, 7, 5, 4] = out1435 := by decide +kernel

def out1436 : List Schedule := []

theorem checked1436 : fastSearch 7 11 [3, 2, 0, 6, 1, 7, 5, 4] = out1436 := by decide +kernel

theorem next1437 : fastNext 7 [0, 2, 3, 1, 6, 4, 5, 7] = [[[0, 2, 3], [1], [6], [4], [5], [7]], [[0, 2], [3], [1, 6], [4], [5], [7]], [[0], [2, 3], [1, 6], [4], [5], [7]], [[0, 2], [3], [1], [6], [4, 5], [7]], [[0], [2, 3], [1], [6], [4, 5], [7]], [[0], [2], [3], [1, 6], [4, 5], [7]], [[0, 2, 3], [1, 6], [4, 5], [7]], [[0, 2, 3], [1], [6], [4], [5, 7]], [[0, 2, 3], [1], [6], [4, 5, 7]], [[0, 2], [3], [1, 6], [4, 5, 7]], [[0], [2, 3], [1, 6], [4, 5, 7]], [[0, 2, 3], [1, 6], [4, 5, 7]]] := by decide +kernel

def out1438 : List Schedule := []

theorem checked1438 : fastSearch 7 10 [2, 6, 0, 4, 1, 3, 5, 7] = out1438 := by decide +kernel

def out1439 : List Schedule := []

theorem checked1439 : fastSearch 7 10 [2, 6, 0, 1, 4, 5, 3, 7] = out1439 := by decide +kernel

end MarkedDeterminantCoverage7
