/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction70
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction70.checked1400
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1400 : List Schedule := []

theorem checked1400 : fastSearch 0 11 [0, 3, 1, 2, 7, 4, 6, 5] = out1400 := by decide +kernel

def out1401 : List Schedule := []

theorem checked1401 : fastSearch 0 11 [3, 0, 2, 1, 7, 4, 6, 5] = out1401 := by decide +kernel

def out1402 : List Schedule := []

theorem checked1402 : fastSearch 0 11 [3, 0, 7, 4, 2, 1, 6, 5] = out1402 := by decide +kernel

theorem next1403 : fastNext 0 [0, 3, 1, 2, 4, 7, 5, 6] = [[[0], [3], [1, 2, 4], [7], [5], [6]], [[0, 3], [1, 2, 4], [7], [5], [6]], [[0], [3], [1, 2], [4, 7], [5], [6]], [[0], [3], [1], [2, 4, 7], [5], [6]], [[0, 3], [1], [2, 4, 7], [5], [6]], [[0, 3], [1, 2, 4, 7], [5], [6]], [[0], [3], [1, 2], [4], [7], [5, 6]], [[0], [3], [1], [2, 4], [7], [5, 6]], [[0], [3], [1], [2], [4, 7], [5, 6]], [[0, 3], [1, 2], [4, 7], [5, 6]], [[0, 3], [1, 2, 4, 7], [5, 6]]] := by decide +kernel

def out1404 : List Schedule := []

theorem checked1404 : fastSearch 0 10 [0, 3, 7, 4, 1, 2, 5, 6] = out1404 := by decide +kernel

def out1405 : List Schedule := []

theorem checked1405 : fastSearch 0 10 [3, 0, 7, 4, 1, 2, 5, 6] = out1405 := by decide +kernel

def out1406 : List Schedule := []

theorem checked1406 : fastSearch 0 10 [0, 3, 4, 1, 7, 5, 2, 6] = out1406 := by decide +kernel

def out1407 : List Schedule := []

theorem checked1407 : fastSearch 0 10 [0, 3, 1, 7, 4, 5, 2, 6] = out1407 := by decide +kernel

def out1408 : List Schedule := []

theorem checked1408 : fastSearch 0 10 [0, 3, 1, 7, 4, 2, 6, 5] = out1408 := by decide +kernel

def out1409 : List Schedule := []

theorem checked1409 : fastSearch 0 10 [0, 3, 1, 4, 7, 6, 5, 2] = out1409 := by decide +kernel

def out1410 : List Schedule := []

theorem checked1410 : fastSearch 0 10 [3, 0, 1, 4, 7, 6, 5, 2] = out1410 := by decide +kernel

def out1411 : List Schedule := []

theorem checked1411 : fastSearch 0 10 [0, 3, 7, 4, 1, 6, 5, 2] = out1411 := by decide +kernel

def out1412 : List Schedule := []

theorem checked1412 : fastSearch 0 10 [3, 0, 7, 4, 1, 6, 5, 2] = out1412 := by decide +kernel

theorem next1413 : fastNext 0 [0, 3, 1, 4, 7, 2, 5, 6] = [[[0], [3], [1, 4, 7], [2], [5], [6]], [[0, 3], [1, 4, 7], [2], [5], [6]], [[0], [3], [1, 4], [7], [2, 5], [6]], [[0], [3], [1], [4, 7], [2, 5], [6]], [[0], [3], [1, 4], [7], [2], [5, 6]], [[0], [3], [1], [4, 7], [2], [5, 6]], [[0], [3], [1], [4], [7], [2, 5, 6]], [[0, 3], [1], [4], [7], [2, 5, 6]], [[0], [3], [1, 4, 7], [2, 5, 6]], [[0, 3], [1, 4, 7], [2, 5, 6]]] := by decide +kernel

def out1414 : List Schedule := []

theorem checked1414 : fastSearch 0 10 [0, 4, 1, 7, 3, 2, 5, 6] = out1414 := by decide +kernel

def out1415 : List Schedule := []

theorem checked1415 : fastSearch 0 10 [0, 4, 1, 3, 7, 5, 2, 6] = out1415 := by decide +kernel

def out1416 : List Schedule := []

theorem checked1416 : fastSearch 0 10 [0, 1, 4, 7, 3, 5, 2, 6] = out1416 := by decide +kernel

def out1417 : List Schedule := []

theorem checked1417 : fastSearch 0 10 [4, 1, 0, 7, 3, 5, 2, 6] = out1417 := by decide +kernel

def out1418 : List Schedule := []

theorem checked1418 : fastSearch 0 10 [0, 4, 1, 3, 7, 2, 6, 5] = out1418 := by decide +kernel

def out1419 : List Schedule := []

theorem checked1419 : fastSearch 0 10 [0, 1, 4, 7, 3, 2, 6, 5] = out1419 := by decide +kernel

end MarkedDeterminantCoverage0
