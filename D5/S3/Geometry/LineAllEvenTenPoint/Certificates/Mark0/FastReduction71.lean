/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction71
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction71.checked1420
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1420 : List Schedule := []

theorem checked1420 : fastSearch 0 10 [4, 1, 0, 7, 3, 2, 6, 5] = out1420 := by decide +kernel

def out1421 : List Schedule := []

theorem checked1421 : fastSearch 0 10 [0, 1, 4, 3, 7, 6, 5, 2] = out1421 := by decide +kernel

def out1422 : List Schedule := []

theorem checked1422 : fastSearch 0 10 [1, 0, 4, 3, 7, 6, 5, 2] = out1422 := by decide +kernel

def out1423 : List Schedule := []

theorem checked1423 : fastSearch 0 10 [4, 1, 0, 3, 7, 6, 5, 2] = out1423 := by decide +kernel

def out1424 : List Schedule := []

theorem checked1424 : fastSearch 0 10 [0, 4, 1, 7, 3, 6, 5, 2] = out1424 := by decide +kernel

def out1425 : List Schedule := []

theorem checked1425 : fastSearch 0 10 [4, 1, 0, 7, 3, 6, 5, 2] = out1425 := by decide +kernel

theorem next1426 : fastNext 0 [0, 1, 4, 3, 7, 2, 5, 6] = [[[0], [1, 4], [3, 7], [2], [5], [6]], [[0], [1, 4], [3], [7], [2, 5], [6]], [[0], [1], [4], [3, 7], [2, 5], [6]], [[0, 1, 4], [3, 7], [2, 5], [6]], [[0], [1, 4], [3], [7], [2], [5, 6]], [[0], [1], [4], [3, 7], [2], [5, 6]], [[0, 1, 4], [3, 7], [2], [5, 6]], [[0], [1], [4], [3], [7], [2, 5, 6]], [[0, 1], [4], [3], [7], [2, 5, 6]], [[0, 1, 4], [3], [7], [2, 5, 6]], [[0], [1, 4], [3, 7], [2, 5, 6]], [[0, 1, 4], [3, 7], [2, 5, 6]]] := by decide +kernel

def out1427 : List Schedule := []

theorem checked1427 : fastSearch 0 11 [4, 3, 1, 0, 7, 2, 5, 6] = out1427 := by decide +kernel

def out1428 : List Schedule := []

theorem checked1428 : fastSearch 0 10 [0, 4, 3, 1, 7, 2, 6, 5] = out1428 := by decide +kernel

def out1429 : List Schedule := []

theorem checked1429 : fastSearch 0 10 [0, 1, 7, 4, 3, 2, 6, 5] = out1429 := by decide +kernel

def out1430 : List Schedule := []

theorem checked1430 : fastSearch 0 10 [1, 0, 7, 4, 3, 2, 6, 5] = out1430 := by decide +kernel

def out1431 : List Schedule := []

theorem checked1431 : fastSearch 0 10 [7, 4, 3, 1, 0, 2, 6, 5] = out1431 := by decide +kernel

def out1432 : List Schedule := []

theorem checked1432 : fastSearch 0 10 [0, 3, 1, 4, 7, 6, 2, 5] = out1432 := by decide +kernel

def out1433 : List Schedule := []

theorem checked1433 : fastSearch 0 10 [0, 1, 4, 3, 7, 6, 2, 5] = out1433 := by decide +kernel

def out1434 : List Schedule := []

theorem checked1434 : fastSearch 0 10 [4, 3, 1, 0, 7, 6, 2, 5] = out1434 := by decide +kernel

def out1435 : List Schedule := []

theorem checked1435 : fastSearch 0 10 [0, 1, 3, 7, 4, 6, 2, 5] = out1435 := by decide +kernel

def out1436 : List Schedule := []

theorem checked1436 : fastSearch 0 10 [3, 1, 0, 7, 4, 6, 2, 5] = out1436 := by decide +kernel

def out1437 : List Schedule := []

theorem checked1437 : fastSearch 0 10 [7, 4, 3, 1, 0, 6, 2, 5] = out1437 := by decide +kernel

theorem next1438 : fastNext 0 [0, 1, 3, 4, 7, 2, 6, 5] = [[[0], [1, 3, 4], [7], [2], [6], [5]], [[0], [1, 3], [4, 7], [2], [6], [5]], [[0], [1], [3, 4, 7], [2], [6], [5]], [[0, 1], [3, 4, 7], [2], [6], [5]], [[0, 1, 3, 4, 7], [2], [6], [5]], [[0], [1, 3], [4], [7], [2, 6], [5]], [[0], [1], [3, 4], [7], [2, 6], [5]], [[0, 1, 3, 4], [7], [2, 6], [5]], [[0], [1], [3], [4, 7], [2, 6], [5]], [[0, 1, 3], [4, 7], [2, 6], [5]], [[0, 1, 3, 4, 7], [2, 6], [5]]] := by decide +kernel

def out1439 : List Schedule := []

theorem checked1439 : fastSearch 0 11 [3, 1, 0, 4, 7, 2, 6, 5] = out1439 := by decide +kernel

end MarkedDeterminantCoverage0
