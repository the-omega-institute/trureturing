/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction67
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction67.checked1340
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1340 : List Schedule := []

theorem checked1340 : fastSearch 0 12 [0, 2, 7, 5, 4, 3, 1, 6] = out1340 := by decide +kernel

def out1341 : List Schedule := []

theorem checked1341 : fastSearch 0 12 [2, 0, 7, 5, 4, 3, 1, 6] = out1341 := by decide +kernel

theorem next1342 : fastNext 0 [0, 2, 1, 3, 4, 5, 7, 6] = [[[0], [2], [1, 3, 4], [5], [7], [6]], [[0, 2], [1, 3, 4], [5], [7], [6]], [[0], [2], [1, 3], [4, 5], [7], [6]], [[0], [2], [1], [3, 4, 5], [7], [6]], [[0, 2], [1], [3, 4, 5], [7], [6]], [[0, 2], [1, 3, 4, 5], [7], [6]], [[0], [2], [1, 3], [4], [5, 7], [6]], [[0], [2], [1], [3, 4], [5, 7], [6]], [[0], [2], [1], [3], [4, 5, 7], [6]], [[0, 2], [1], [3], [4, 5, 7], [6]], [[0, 2], [1], [3, 4, 5, 7], [6]], [[0], [2], [1, 3, 4, 5, 7], [6]], [[0, 2], [1, 3, 4, 5, 7], [6]]] := by decide +kernel

def out1343 : List Schedule := []

theorem checked1343 : fastSearch 0 10 [0, 4, 3, 5, 1, 2, 7, 6] = out1343 := by decide +kernel

def out1344 : List Schedule := []

theorem checked1344 : fastSearch 0 10 [0, 4, 3, 1, 5, 7, 2, 6] = out1344 := by decide +kernel

def out1345 : List Schedule := []

theorem checked1345 : fastSearch 0 9 [0, 5, 4, 3, 1, 7, 2, 6] = out1345 := by decide +kernel

def out1346 : List Schedule := []

theorem checked1346 : fastSearch 0 9 [0, 4, 3, 5, 7, 1, 2, 6] = out1346 := by decide +kernel

def out1347 : List Schedule := []

theorem checked1347 : fastSearch 0 9 [0, 3, 5, 4, 7, 1, 2, 6] = out1347 := by decide +kernel

def out1348 : List Schedule := []

theorem checked1348 : fastSearch 0 9 [5, 4, 3, 0, 7, 1, 2, 6] = out1348 := by decide +kernel

def out1349 : List Schedule := []

theorem checked1349 : fastSearch 0 9 [0, 4, 3, 5, 1, 7, 6, 2] = out1349 := by decide +kernel

def out1350 : List Schedule := []

theorem checked1350 : fastSearch 0 9 [5, 4, 3, 0, 1, 7, 6, 2] = out1350 := by decide +kernel

def out1351 : List Schedule := []

theorem checked1351 : fastSearch 0 9 [0, 3, 4, 5, 7, 1, 6, 2] = out1351 := by decide +kernel

def out1352 : List Schedule := []

theorem checked1352 : fastSearch 0 9 [4, 3, 0, 5, 7, 1, 6, 2] = out1352 := by decide +kernel

def out1353 : List Schedule := []

theorem checked1353 : fastSearch 0 9 [3, 0, 5, 4, 7, 1, 6, 2] = out1353 := by decide +kernel

def out1354 : List Schedule := []

theorem checked1354 : fastSearch 0 9 [0, 5, 4, 3, 7, 1, 6, 2] = out1354 := by decide +kernel

def out1355 : List Schedule := []

theorem checked1355 : fastSearch 0 9 [5, 4, 3, 0, 7, 1, 6, 2] = out1355 := by decide +kernel

theorem next1356 : fastNext 0 [0, 3, 4, 5, 1, 7, 2, 6] = [[[0], [3, 4, 5], [1], [7], [2], [6]], [[0], [3, 4], [5], [1, 7], [2], [6]], [[0], [3], [4, 5], [1, 7], [2], [6]], [[0, 3, 4, 5], [1, 7], [2], [6]], [[0], [3, 4], [5], [1], [7], [2, 6]], [[0], [3], [4, 5], [1], [7], [2, 6]], [[0, 3, 4, 5], [1], [7], [2, 6]], [[0], [3], [4], [5], [1, 7], [2, 6]], [[0, 3, 4], [5], [1, 7], [2, 6]], [[0, 3], [4, 5], [1, 7], [2, 6]], [[0], [3, 4, 5], [1, 7], [2, 6]], [[0, 3, 4, 5], [1, 7], [2, 6]]] := by decide +kernel

def out1357 : List Schedule := []

theorem checked1357 : fastSearch 0 10 [4, 3, 0, 5, 1, 7, 2, 6] = out1357 := by decide +kernel

theorem next1358 : fastNext 0 [0, 3, 4, 1, 5, 2, 7, 6] = [[[0], [3, 4], [1, 5], [2], [7], [6]], [[0], [3, 4], [1], [5], [2, 7], [6]], [[0], [3], [4], [1, 5], [2, 7], [6]], [[0, 3, 4], [1, 5], [2, 7], [6]]] := by decide +kernel

def out1359 : List Schedule := []

theorem checked1359 : fastSearch 0 10 [0, 4, 3, 2, 1, 7, 5, 6] = out1359 := by decide +kernel

end MarkedDeterminantCoverage0
