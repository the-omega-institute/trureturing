/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction68
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction68.next1360
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next1360 : fastNext 7 [2, 3, 0, 1, 6, 4, 5, 7] = [[[2, 3], [0, 1], [6], [4], [5], [7]], [[2, 3], [0], [1, 6], [4], [5], [7]], [[2], [3], [0, 1, 6], [4], [5], [7]], [[2, 3], [0], [1], [6], [4, 5], [7]], [[2], [3], [0, 1], [6], [4, 5], [7]], [[2], [3], [0], [1, 6], [4, 5], [7]], [[2, 3], [0, 1, 6], [4, 5], [7]], [[2], [3], [0, 1, 6], [4], [5, 7]], [[2, 3], [0, 1], [6], [4, 5, 7]], [[2, 3], [0], [1, 6], [4, 5, 7]], [[2], [3], [0, 1, 6], [4, 5, 7]], [[2, 3], [0, 1, 6], [4, 5, 7]]] := by decide +kernel

def out1361 : List Schedule := []

theorem checked1361 : fastSearch 7 11 [2, 0, 3, 6, 4, 1, 5, 7] = out1361 := by decide +kernel

def out1362 : List Schedule := []

theorem checked1362 : fastSearch 7 11 [2, 0, 3, 6, 4, 1, 7, 5] = out1362 := by decide +kernel

theorem next1363 : fastNext 7 [2, 0, 3, 1, 4, 6, 5, 7] = [[[2], [0, 3], [1, 4], [6], [5], [7]], [[2], [0, 3], [1], [4, 6], [5], [7]], [[2], [0], [3], [1, 4, 6], [5], [7]], [[2], [0], [3], [1, 4, 6], [5, 7]]] := by decide +kernel

def out1364 : List Schedule := []

theorem checked1364 : fastSearch 7 11 [4, 2, 0, 3, 1, 6, 5, 7] = out1364 := by decide +kernel

def out1365 : List Schedule := []

theorem checked1365 : fastSearch 7 10 [2, 0, 4, 6, 3, 5, 1, 7] = out1365 := by decide +kernel

def out1366 : List Schedule := []

theorem checked1366 : fastSearch 7 10 [2, 4, 0, 6, 3, 7, 5, 1] = out1366 := by decide +kernel

theorem next1367 : fastNext 7 [2, 0, 4, 3, 6, 1, 5, 7] = [[[2], [0, 4], [3, 6], [1], [5], [7]], [[2], [0, 4], [3], [6], [1, 5], [7]], [[2], [0], [4], [3, 6], [1, 5], [7]], [[2], [0, 4], [3, 6], [1, 5, 7]]] := by decide +kernel

def out1368 : List Schedule := []

theorem checked1368 : fastSearch 7 10 [4, 0, 3, 2, 6, 1, 5, 7] = out1368 := by decide +kernel

def out1369 : List Schedule := []

theorem checked1369 : fastSearch 7 10 [4, 0, 2, 6, 3, 1, 5, 7] = out1369 := by decide +kernel

def out1370 : List Schedule := []

theorem checked1370 : fastSearch 7 10 [0, 4, 6, 3, 2, 1, 5, 7] = out1370 := by decide +kernel

def out1371 : List Schedule := []

theorem checked1371 : fastSearch 7 10 [4, 0, 2, 3, 6, 5, 1, 7] = out1371 := by decide +kernel

def out1372 : List Schedule := []

theorem checked1372 : fastSearch 7 10 [0, 4, 2, 6, 3, 5, 1, 7] = out1372 := by decide +kernel

def out1373 : List Schedule := []

theorem checked1373 : fastSearch 7 10 [4, 0, 6, 3, 2, 5, 1, 7] = out1373 := by decide +kernel

def out1374 : List Schedule := []

theorem checked1374 : fastSearch 7 10 [0, 4, 6, 3, 2, 1, 7, 5] = out1374 := by decide +kernel

def out1375 : List Schedule := []

theorem checked1375 : fastSearch 7 10 [4, 0, 3, 2, 6, 7, 5, 1] = out1375 := by decide +kernel

def out1376 : List Schedule := []

theorem checked1376 : fastSearch 7 10 [4, 0, 2, 6, 3, 7, 5, 1] = out1376 := by decide +kernel

def out1377 : List Schedule := []

theorem checked1377 : fastSearch 7 10 [0, 4, 6, 3, 2, 7, 5, 1] = out1377 := by decide +kernel

def out1378 : List Schedule := []

theorem checked1378 : fastSearch 7 10 [4, 0, 6, 3, 2, 7, 5, 1] = out1378 := by decide +kernel

theorem next1379 : fastNext 7 [0, 4, 2, 3, 6, 1, 5, 7] = [[[0, 4], [2, 3], [6], [1], [5], [7]], [[0, 4], [2], [3, 6], [1], [5], [7]], [[0], [4], [2, 3, 6], [1], [5], [7]], [[0, 4], [2], [3], [6], [1, 5], [7]], [[0], [4], [2, 3], [6], [1, 5], [7]], [[0], [4], [2], [3, 6], [1, 5], [7]], [[0, 4], [2, 3, 6], [1, 5], [7]], [[0], [4], [2, 3, 6], [1], [5, 7]], [[0, 4], [2, 3], [6], [1, 5, 7]], [[0, 4], [2], [3, 6], [1, 5, 7]], [[0], [4], [2, 3, 6], [1, 5, 7]], [[0, 4], [2, 3, 6], [1, 5, 7]]] := by decide +kernel

end MarkedDeterminantCoverage7
