/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction70
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction70.checked1400
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1400 : List Schedule := []

theorem checked1400 : fastSearch 7 10 [2, 6, 3, 0, 5, 4, 1, 7] = out1400 := by decide +kernel

def out1401 : List Schedule := []

theorem checked1401 : fastSearch 7 10 [2, 6, 3, 0, 1, 4, 7, 5] = out1401 := by decide +kernel

def out1402 : List Schedule := []

theorem checked1402 : fastSearch 7 10 [2, 6, 3, 0, 1, 7, 5, 4] = out1402 := by decide +kernel

def out1403 : List Schedule := []

theorem checked1403 : fastSearch 7 10 [2, 3, 0, 6, 7, 5, 4, 1] = out1403 := by decide +kernel

def out1404 : List Schedule := []

theorem checked1404 : fastSearch 7 10 [2, 0, 6, 3, 7, 5, 4, 1] = out1404 := by decide +kernel

def out1405 : List Schedule := []

theorem checked1405 : fastSearch 7 10 [2, 6, 3, 0, 7, 5, 4, 1] = out1405 := by decide +kernel

theorem next1406 : fastNext 7 [2, 0, 3, 6, 1, 4, 5, 7] = [[[2], [0, 3, 6], [1], [4], [5], [7]], [[2], [0, 3], [6], [1, 4], [5], [7]], [[2], [0], [3, 6], [1, 4], [5], [7]], [[2], [0, 3], [6], [1], [4, 5], [7]], [[2], [0], [3, 6], [1], [4, 5], [7]], [[2], [0], [3], [6], [1, 4, 5], [7]], [[2], [0, 3, 6], [1, 4, 5], [7]], [[2], [0, 3, 6], [1], [4], [5, 7]], [[2], [0, 3, 6], [1], [4, 5, 7]], [[2], [0, 3], [6], [1, 4, 5, 7]], [[2], [0], [3, 6], [1, 4, 5, 7]], [[2], [0, 3, 6], [1, 4, 5, 7]]] := by decide +kernel

def out1407 : List Schedule := []

theorem checked1407 : fastSearch 7 10 [3, 0, 6, 2, 1, 4, 5, 7] = out1407 := by decide +kernel

def out1408 : List Schedule := []

theorem checked1408 : fastSearch 7 10 [3, 0, 2, 6, 4, 1, 5, 7] = out1408 := by decide +kernel

def out1409 : List Schedule := []

theorem checked1409 : fastSearch 7 10 [0, 3, 6, 2, 4, 1, 5, 7] = out1409 := by decide +kernel

def out1410 : List Schedule := []

theorem checked1410 : fastSearch 7 10 [3, 0, 2, 6, 1, 5, 4, 7] = out1410 := by decide +kernel

def out1411 : List Schedule := []

theorem checked1411 : fastSearch 7 10 [0, 3, 6, 2, 1, 5, 4, 7] = out1411 := by decide +kernel

def out1412 : List Schedule := []

theorem checked1412 : fastSearch 7 10 [0, 3, 2, 6, 5, 4, 1, 7] = out1412 := by decide +kernel

def out1413 : List Schedule := []

theorem checked1413 : fastSearch 7 10 [3, 0, 6, 2, 5, 4, 1, 7] = out1413 := by decide +kernel

def out1414 : List Schedule := []

theorem checked1414 : fastSearch 7 10 [3, 0, 6, 2, 4, 1, 7, 5] = out1414 := by decide +kernel

def out1415 : List Schedule := []

theorem checked1415 : fastSearch 7 10 [3, 0, 6, 2, 1, 7, 5, 4] = out1415 := by decide +kernel

def out1416 : List Schedule := []

theorem checked1416 : fastSearch 7 10 [3, 0, 2, 6, 7, 5, 4, 1] = out1416 := by decide +kernel

def out1417 : List Schedule := []

theorem checked1417 : fastSearch 7 10 [0, 3, 6, 2, 7, 5, 4, 1] = out1417 := by decide +kernel

def out1418 : List Schedule := []

theorem checked1418 : fastSearch 7 10 [3, 0, 6, 2, 7, 5, 4, 1] = out1418 := by decide +kernel

theorem next1419 : fastNext 7 [0, 3, 2, 6, 1, 4, 5, 7] = [[[0, 3], [2, 6], [1], [4], [5], [7]], [[0, 3], [2], [6], [1, 4], [5], [7]], [[0], [3], [2, 6], [1, 4], [5], [7]], [[0, 3], [2], [6], [1], [4, 5], [7]], [[0], [3], [2, 6], [1], [4, 5], [7]], [[0], [3], [2], [6], [1, 4, 5], [7]], [[0, 3], [2, 6], [1, 4, 5], [7]], [[0, 3], [2, 6], [1, 4], [5, 7]], [[0, 3], [2, 6], [1], [4, 5, 7]], [[0, 3], [2], [6], [1, 4, 5, 7]], [[0], [3], [2, 6], [1, 4, 5, 7]], [[0, 3], [2, 6], [1, 4, 5, 7]]] := by decide +kernel

end MarkedDeterminantCoverage7
