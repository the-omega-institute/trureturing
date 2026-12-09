/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction67
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction67.checked1340
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1340 : List Schedule := []

theorem checked1340 : fastSearch 7 9 [2, 3, 4, 6, 0, 5, 1, 7] = out1340 := by decide +kernel

def out1341 : List Schedule := []

theorem checked1341 : fastSearch 7 9 [4, 3, 2, 6, 0, 5, 1, 7] = out1341 := by decide +kernel

def out1342 : List Schedule := []

theorem checked1342 : fastSearch 7 9 [4, 3, 2, 0, 6, 1, 7, 5] = out1342 := by decide +kernel

def out1343 : List Schedule := []

theorem checked1343 : fastSearch 7 9 [4, 3, 2, 0, 6, 7, 5, 1] = out1343 := by decide +kernel

def out1344 : List Schedule := []

theorem checked1344 : fastSearch 7 9 [3, 2, 4, 6, 0, 7, 5, 1] = out1344 := by decide +kernel

def out1345 : List Schedule := []

theorem checked1345 : fastSearch 7 9 [2, 4, 3, 6, 0, 7, 5, 1] = out1345 := by decide +kernel

def out1346 : List Schedule := []

theorem checked1346 : fastSearch 7 9 [4, 3, 2, 6, 0, 7, 5, 1] = out1346 := by decide +kernel

theorem next1347 : fastNext 7 [2, 3, 4, 0, 6, 1, 5, 7] = [[[2, 3, 4], [0], [6], [1], [5], [7]], [[2, 3], [4], [0, 6], [1], [5], [7]], [[2], [3, 4], [0, 6], [1], [5], [7]], [[2, 3], [4], [0], [6], [1, 5], [7]], [[2], [3, 4], [0], [6], [1, 5], [7]], [[2], [3], [4], [0, 6], [1, 5], [7]], [[2, 3, 4], [0, 6], [1, 5], [7]], [[2, 3, 4], [0], [6], [1], [5, 7]], [[2, 3, 4], [0], [6], [1, 5, 7]], [[2, 3], [4], [0, 6], [1, 5, 7]], [[2], [3, 4], [0, 6], [1, 5, 7]], [[2, 3, 4], [0, 6], [1, 5, 7]]] := by decide +kernel

def out1348 : List Schedule := []

theorem checked1348 : fastSearch 7 10 [3, 2, 4, 0, 6, 1, 7, 5] = out1348 := by decide +kernel

theorem next1349 : fastNext 7 [2, 3, 0, 4, 1, 6, 5, 7] = [[[2, 3], [0, 4], [1], [6], [5], [7]], [[2, 3], [0], [4], [1, 6], [5], [7]], [[2], [3], [0, 4], [1, 6], [5], [7]], [[2, 3], [0, 4], [1, 6], [5, 7]]] := by decide +kernel

def out1350 : List Schedule := []

theorem checked1350 : fastSearch 7 10 [3, 2, 1, 0, 6, 4, 5, 7] = out1350 := by decide +kernel

def out1351 : List Schedule := []

theorem checked1351 : fastSearch 7 10 [3, 2, 0, 6, 1, 4, 5, 7] = out1351 := by decide +kernel

def out1352 : List Schedule := []

theorem checked1352 : fastSearch 7 10 [2, 3, 6, 1, 0, 4, 5, 7] = out1352 := by decide +kernel

def out1353 : List Schedule := []

theorem checked1353 : fastSearch 7 10 [2, 3, 0, 6, 1, 5, 4, 7] = out1353 := by decide +kernel

def out1354 : List Schedule := []

theorem checked1354 : fastSearch 7 10 [3, 2, 6, 1, 0, 5, 4, 7] = out1354 := by decide +kernel

def out1355 : List Schedule := []

theorem checked1355 : fastSearch 7 10 [2, 3, 6, 1, 0, 4, 7, 5] = out1355 := by decide +kernel

def out1356 : List Schedule := []

theorem checked1356 : fastSearch 7 10 [3, 2, 1, 0, 6, 7, 5, 4] = out1356 := by decide +kernel

def out1357 : List Schedule := []

theorem checked1357 : fastSearch 7 10 [3, 2, 0, 6, 1, 7, 5, 4] = out1357 := by decide +kernel

def out1358 : List Schedule := []

theorem checked1358 : fastSearch 7 10 [2, 3, 6, 1, 0, 7, 5, 4] = out1358 := by decide +kernel

def out1359 : List Schedule := []

theorem checked1359 : fastSearch 7 10 [3, 2, 6, 1, 0, 7, 5, 4] = out1359 := by decide +kernel

end MarkedDeterminantCoverage7
