/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction69
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction69.checked1380
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1380 : List Schedule := []

theorem checked1380 : fastSearch 7 11 [4, 2, 0, 3, 1, 6, 7, 5] = out1380 := by decide +kernel

theorem next1381 : fastNext 7 [0, 2, 4, 3, 1, 6, 5, 7] = [[[0, 2, 4], [3], [1], [6], [5], [7]], [[0, 2], [4], [3], [1, 6], [5], [7]], [[0], [2, 4], [3], [1, 6], [5], [7]], [[0, 2, 4], [3], [1], [6], [5, 7]]] := by decide +kernel

def out1382 : List Schedule := []

theorem checked1382 : fastSearch 7 10 [2, 6, 0, 3, 4, 1, 5, 7] = out1382 := by decide +kernel

def out1383 : List Schedule := []

theorem checked1383 : fastSearch 7 10 [2, 6, 0, 3, 1, 5, 4, 7] = out1383 := by decide +kernel

def out1384 : List Schedule := []

theorem checked1384 : fastSearch 7 10 [2, 0, 6, 3, 5, 4, 1, 7] = out1384 := by decide +kernel

def out1385 : List Schedule := []

theorem checked1385 : fastSearch 7 10 [2, 6, 0, 3, 7, 5, 4, 1] = out1385 := by decide +kernel

theorem next1386 : fastNext 7 [2, 0, 6, 3, 1, 4, 5, 7] = [[[2], [0, 6], [3], [1, 4], [5], [7]], [[2], [0, 6], [3], [1], [4, 5], [7]], [[2], [0], [6], [3], [1, 4, 5], [7]], [[2], [0, 6], [3], [1, 4, 5, 7]]] := by decide +kernel

def out1387 : List Schedule := []

theorem checked1387 : fastSearch 7 11 [2, 0, 1, 6, 3, 5, 4, 7] = out1387 := by decide +kernel

def out1388 : List Schedule := []

theorem checked1388 : fastSearch 7 11 [2, 3, 1, 0, 6, 4, 7, 5] = out1388 := by decide +kernel

def out1389 : List Schedule := []

theorem checked1389 : fastSearch 7 11 [2, 0, 6, 3, 1, 4, 7, 5] = out1389 := by decide +kernel

def out1390 : List Schedule := []

theorem checked1390 : fastSearch 7 11 [2, 6, 3, 1, 0, 4, 7, 5] = out1390 := by decide +kernel

def out1391 : List Schedule := []

theorem checked1391 : fastSearch 7 11 [2, 3, 1, 0, 6, 7, 5, 4] = out1391 := by decide +kernel

def out1392 : List Schedule := []

theorem checked1392 : fastSearch 7 11 [2, 0, 6, 3, 1, 7, 5, 4] = out1392 := by decide +kernel

def out1393 : List Schedule := []

theorem checked1393 : fastSearch 7 11 [2, 6, 3, 1, 0, 7, 5, 4] = out1393 := by decide +kernel

theorem next1394 : fastNext 7 [2, 0, 1, 3, 6, 4, 5, 7] = [[[2], [0, 1, 3], [6], [4], [5], [7]], [[2], [0, 1], [3, 6], [4], [5], [7]], [[2], [0], [1, 3, 6], [4], [5], [7]], [[2], [0, 1], [3], [6], [4, 5], [7]], [[2], [0], [1, 3], [6], [4, 5], [7]], [[2], [0], [1], [3, 6], [4, 5], [7]], [[2], [0, 1, 3], [6], [4], [5, 7]], [[2], [0], [1, 3, 6], [4], [5, 7]], [[2], [0, 1, 3, 6], [4], [5, 7]], [[2], [0, 1, 3], [6], [4, 5, 7]], [[2], [0, 1], [3, 6], [4, 5, 7]], [[2], [0], [1, 3, 6], [4, 5, 7]], [[2], [0, 1, 3, 6], [4, 5, 7]]] := by decide +kernel

def out1395 : List Schedule := []

theorem checked1395 : fastSearch 7 10 [2, 6, 3, 0, 1, 4, 5, 7] = out1395 := by decide +kernel

def out1396 : List Schedule := []

theorem checked1396 : fastSearch 7 10 [2, 3, 0, 6, 4, 1, 5, 7] = out1396 := by decide +kernel

def out1397 : List Schedule := []

theorem checked1397 : fastSearch 7 10 [2, 0, 6, 3, 4, 1, 5, 7] = out1397 := by decide +kernel

def out1398 : List Schedule := []

theorem checked1398 : fastSearch 7 10 [2, 0, 6, 3, 1, 5, 4, 7] = out1398 := by decide +kernel

def out1399 : List Schedule := []

theorem checked1399 : fastSearch 7 10 [2, 0, 3, 6, 5, 4, 1, 7] = out1399 := by decide +kernel

end MarkedDeterminantCoverage7
