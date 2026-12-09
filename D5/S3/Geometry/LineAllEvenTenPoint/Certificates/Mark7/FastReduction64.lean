/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction64
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction64.checked1280
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1280 : List Schedule := []

theorem checked1280 : fastSearch 7 10 [1, 2, 6, 0, 5, 3, 4, 7] = out1280 := by decide +kernel

def out1281 : List Schedule := []

theorem checked1281 : fastSearch 7 10 [2, 1, 6, 0, 5, 3, 7, 4] = out1281 := by decide +kernel

theorem next1282 : fastNext 7 [1, 2, 0, 6, 3, 5, 4, 7] = [[[1, 2], [0, 6], [3], [5], [4], [7]], [[1, 2], [0], [6], [3, 5], [4], [7]], [[1], [2], [0, 6], [3, 5], [4], [7]], [[1, 2], [0, 6], [3, 5], [4, 7]]] := by decide +kernel

def out1283 : List Schedule := []

theorem checked1283 : fastSearch 7 11 [2, 1, 6, 3, 0, 5, 4, 7] = out1283 := by decide +kernel

def out1284 : List Schedule := []

theorem checked1284 : fastSearch 7 11 [1, 2, 6, 3, 0, 4, 7, 5] = out1284 := by decide +kernel

def out1285 : List Schedule := []

theorem checked1285 : fastSearch 7 11 [2, 1, 3, 0, 6, 7, 5, 4] = out1285 := by decide +kernel

def out1286 : List Schedule := []

theorem checked1286 : fastSearch 7 11 [2, 1, 0, 6, 3, 7, 5, 4] = out1286 := by decide +kernel

def out1287 : List Schedule := []

theorem checked1287 : fastSearch 7 11 [1, 2, 6, 3, 0, 7, 5, 4] = out1287 := by decide +kernel

def out1288 : List Schedule := []

theorem checked1288 : fastSearch 7 11 [2, 1, 6, 3, 0, 7, 5, 4] = out1288 := by decide +kernel

theorem next1289 : fastNext 7 [1, 2, 0, 3, 6, 4, 5, 7] = [[[1, 2], [0, 3], [6], [4], [5], [7]], [[1, 2], [0], [3, 6], [4], [5], [7]], [[1], [2], [0, 3, 6], [4], [5], [7]], [[1, 2], [0], [3], [6], [4, 5], [7]], [[1], [2], [0, 3], [6], [4, 5], [7]], [[1], [2], [0], [3, 6], [4, 5], [7]], [[1, 2], [0, 3, 6], [4, 5], [7]], [[1], [2], [0, 3, 6], [4], [5, 7]], [[1, 2], [0, 3], [6], [4, 5, 7]], [[1, 2], [0], [3, 6], [4, 5, 7]], [[1], [2], [0, 3, 6], [4, 5, 7]], [[1, 2], [0, 3, 6], [4, 5, 7]]] := by decide +kernel

def out1290 : List Schedule := []

theorem checked1290 : fastSearch 7 10 [3, 1, 6, 0, 2, 4, 5, 7] = out1290 := by decide +kernel

def out1291 : List Schedule := []

theorem checked1291 : fastSearch 7 9 [6, 3, 1, 0, 4, 2, 5, 7] = out1291 := by decide +kernel

def out1292 : List Schedule := []

theorem checked1292 : fastSearch 7 9 [3, 1, 6, 4, 0, 2, 5, 7] = out1292 := by decide +kernel

def out1293 : List Schedule := []

theorem checked1293 : fastSearch 7 9 [1, 6, 3, 4, 0, 2, 5, 7] = out1293 := by decide +kernel

def out1294 : List Schedule := []

theorem checked1294 : fastSearch 7 9 [3, 1, 6, 0, 4, 5, 2, 7] = out1294 := by decide +kernel

def out1295 : List Schedule := []

theorem checked1295 : fastSearch 7 9 [1, 6, 3, 0, 4, 5, 2, 7] = out1295 := by decide +kernel

def out1296 : List Schedule := []

theorem checked1296 : fastSearch 7 9 [1, 3, 6, 4, 0, 5, 2, 7] = out1296 := by decide +kernel

def out1297 : List Schedule := []

theorem checked1297 : fastSearch 7 9 [6, 3, 1, 4, 0, 5, 2, 7] = out1297 := by decide +kernel

def out1298 : List Schedule := []

theorem checked1298 : fastSearch 7 9 [6, 3, 1, 0, 4, 2, 7, 5] = out1298 := by decide +kernel

def out1299 : List Schedule := []

theorem checked1299 : fastSearch 7 9 [6, 3, 1, 0, 4, 7, 5, 2] = out1299 := by decide +kernel

end MarkedDeterminantCoverage7
