/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction69
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction69.checked1380
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1380 : List Schedule := []

theorem checked1380 : fastSearch 0 10 [5, 1, 0, 7, 4, 3, 2, 6] = out1380 := by decide +kernel

def out1381 : List Schedule := []

theorem checked1381 : fastSearch 0 10 [0, 5, 1, 3, 4, 7, 6, 2] = out1381 := by decide +kernel

def out1382 : List Schedule := []

theorem checked1382 : fastSearch 0 10 [5, 1, 0, 4, 3, 7, 6, 2] = out1382 := by decide +kernel

def out1383 : List Schedule := []

theorem checked1383 : fastSearch 0 10 [0, 1, 5, 3, 7, 4, 6, 2] = out1383 := by decide +kernel

def out1384 : List Schedule := []

theorem checked1384 : fastSearch 0 10 [5, 1, 0, 3, 7, 4, 6, 2] = out1384 := by decide +kernel

def out1385 : List Schedule := []

theorem checked1385 : fastSearch 0 10 [0, 5, 1, 7, 4, 3, 6, 2] = out1385 := by decide +kernel

def out1386 : List Schedule := []

theorem checked1386 : fastSearch 0 10 [5, 1, 0, 7, 4, 3, 6, 2] = out1386 := by decide +kernel

theorem next1387 : fastNext 0 [0, 1, 5, 3, 4, 7, 2, 6] = [[[0], [1, 5], [3, 4], [7], [2], [6]], [[0], [1, 5], [3], [4, 7], [2], [6]], [[0], [1], [5], [3, 4, 7], [2], [6]], [[0, 1], [5], [3, 4, 7], [2], [6]], [[0, 1, 5], [3, 4, 7], [2], [6]], [[0], [1, 5], [3], [4], [7], [2, 6]], [[0], [1], [5], [3, 4], [7], [2, 6]], [[0, 1, 5], [3, 4], [7], [2, 6]], [[0], [1], [5], [3], [4, 7], [2, 6]], [[0, 1, 5], [3], [4, 7], [2, 6]], [[0], [1, 5], [3, 4, 7], [2, 6]], [[0, 1, 5], [3, 4, 7], [2, 6]]] := by decide +kernel

def out1388 : List Schedule := []

theorem checked1388 : fastSearch 0 11 [5, 3, 1, 0, 4, 7, 2, 6] = out1388 := by decide +kernel

theorem next1389 : fastNext 0 [0, 1, 3, 5, 4, 2, 7, 6] = [[[0], [1, 3, 5], [4], [2], [7], [6]], [[0], [1, 3], [5], [4], [2, 7], [6]], [[0], [1], [3, 5], [4], [2, 7], [6]], [[0, 1, 3, 5], [4], [2, 7], [6]]] := by decide +kernel

def out1390 : List Schedule := []

theorem checked1390 : fastSearch 0 12 [1, 0, 3, 5, 4, 2, 7, 6] = out1390 := by decide +kernel

def out1391 : List Schedule := []

theorem checked1391 : fastSearch 0 12 [3, 1, 0, 5, 4, 2, 7, 6] = out1391 := by decide +kernel

def out1392 : List Schedule := []

theorem checked1392 : fastSearch 0 11 [3, 0, 4, 2, 1, 7, 5, 6] = out1392 := by decide +kernel

def out1393 : List Schedule := []

theorem checked1393 : fastSearch 0 10 [0, 3, 7, 1, 4, 5, 2, 6] = out1393 := by decide +kernel

def out1394 : List Schedule := []

theorem checked1394 : fastSearch 0 10 [0, 3, 7, 1, 4, 2, 6, 5] = out1394 := by decide +kernel

def out1395 : List Schedule := []

theorem checked1395 : fastSearch 0 10 [0, 3, 1, 7, 4, 6, 5, 2] = out1395 := by decide +kernel

def out1396 : List Schedule := []

theorem checked1396 : fastSearch 0 10 [3, 0, 1, 7, 4, 6, 5, 2] = out1396 := by decide +kernel

theorem next1397 : fastNext 0 [0, 3, 1, 7, 4, 2, 5, 6] = [[[0], [3], [1, 7], [4], [2, 5], [6]], [[0], [3], [1, 7], [4], [2], [5, 6]], [[0], [3], [1], [7], [4], [2, 5, 6]], [[0, 3], [1], [7], [4], [2, 5, 6]]] := by decide +kernel

def out1398 : List Schedule := []

theorem checked1398 : fastSearch 0 11 [3, 0, 1, 7, 4, 2, 5, 6] = out1398 := by decide +kernel

def out1399 : List Schedule := []

theorem checked1399 : fastSearch 0 11 [3, 0, 7, 4, 2, 1, 5, 6] = out1399 := by decide +kernel

end MarkedDeterminantCoverage0
