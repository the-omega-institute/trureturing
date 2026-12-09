/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction64
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction64.checked1280
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1280 : List Schedule := []

theorem checked1280 : fastSearch 0 10 [3, 2, 0, 7, 4, 6, 5, 1] = out1280 := by decide +kernel

def out1281 : List Schedule := []

theorem checked1281 : fastSearch 0 10 [0, 7, 3, 2, 4, 6, 5, 1] = out1281 := by decide +kernel

def out1282 : List Schedule := []

theorem checked1282 : fastSearch 0 10 [7, 3, 2, 0, 4, 6, 5, 1] = out1282 := by decide +kernel

theorem next1283 : fastNext 0 [0, 2, 3, 7, 4, 1, 5, 6] = [[[0], [2, 3, 7], [4], [1], [5], [6]], [[0], [2, 3], [7], [4], [1, 5], [6]], [[0], [2], [3, 7], [4], [1, 5], [6]], [[0, 2, 3, 7], [4], [1, 5], [6]], [[0], [2, 3], [7], [4], [1], [5, 6]], [[0], [2], [3, 7], [4], [1], [5, 6]], [[0, 2, 3, 7], [4], [1], [5, 6]], [[0], [2], [3], [7], [4], [1, 5, 6]], [[0, 2], [3], [7], [4], [1, 5, 6]], [[0, 2, 3], [7], [4], [1, 5, 6]], [[0], [2, 3, 7], [4], [1, 5, 6]], [[0, 2, 3, 7], [4], [1, 5, 6]]] := by decide +kernel

def out1284 : List Schedule := []

theorem checked1284 : fastSearch 0 11 [2, 0, 3, 7, 4, 1, 5, 6] = out1284 := by decide +kernel

def out1285 : List Schedule := []

theorem checked1285 : fastSearch 0 11 [3, 2, 0, 7, 4, 1, 5, 6] = out1285 := by decide +kernel

def out1286 : List Schedule := []

theorem checked1286 : fastSearch 0 10 [0, 2, 3, 7, 1, 6, 4, 5] = out1286 := by decide +kernel

def out1287 : List Schedule := []

theorem checked1287 : fastSearch 0 10 [3, 2, 0, 7, 1, 6, 4, 5] = out1287 := by decide +kernel

theorem next1288 : fastNext 0 [0, 2, 3, 1, 7, 4, 6, 5] = [[[0], [2, 3], [1, 7], [4], [6], [5]], [[0], [2, 3], [1], [7], [4, 6], [5]], [[0], [2], [3], [1, 7], [4, 6], [5]], [[0, 2, 3], [1, 7], [4, 6], [5]]] := by decide +kernel

def out1289 : List Schedule := []

theorem checked1289 : fastSearch 0 11 [3, 2, 0, 1, 7, 4, 6, 5] = out1289 := by decide +kernel

def out1290 : List Schedule := []

theorem checked1290 : fastSearch 0 11 [0, 3, 2, 7, 4, 1, 6, 5] = out1290 := by decide +kernel

def out1291 : List Schedule := []

theorem checked1291 : fastSearch 0 11 [3, 2, 0, 7, 4, 1, 6, 5] = out1291 := by decide +kernel

theorem next1292 : fastNext 0 [0, 2, 3, 1, 4, 7, 5, 6] = [[[0], [2, 3], [1, 4], [7], [5], [6]], [[0], [2, 3], [1], [4, 7], [5], [6]], [[0], [2], [3], [1, 4, 7], [5], [6]], [[0, 2], [3], [1, 4, 7], [5], [6]], [[0, 2, 3], [1, 4, 7], [5], [6]], [[0], [2, 3], [1], [4], [7], [5, 6]], [[0], [2], [3], [1, 4], [7], [5, 6]], [[0, 2, 3], [1, 4], [7], [5, 6]], [[0], [2], [3], [1], [4, 7], [5, 6]], [[0, 2, 3], [1], [4, 7], [5, 6]], [[0], [2, 3], [1, 4, 7], [5, 6]], [[0, 2, 3], [1, 4, 7], [5, 6]]] := by decide +kernel

def out1293 : List Schedule := []

theorem checked1293 : fastSearch 0 9 [0, 4, 7, 2, 3, 1, 5, 6] = out1293 := by decide +kernel

def out1294 : List Schedule := []

theorem checked1294 : fastSearch 0 9 [0, 4, 7, 2, 1, 5, 3, 6] = out1294 := by decide +kernel

def out1295 : List Schedule := []

theorem checked1295 : fastSearch 0 9 [0, 4, 2, 7, 5, 3, 1, 6] = out1295 := by decide +kernel

def out1296 : List Schedule := []

theorem checked1296 : fastSearch 0 9 [4, 0, 2, 7, 5, 3, 1, 6] = out1296 := by decide +kernel

def out1297 : List Schedule := []

theorem checked1297 : fastSearch 0 9 [0, 4, 7, 2, 1, 3, 6, 5] = out1297 := by decide +kernel

def out1298 : List Schedule := []

theorem checked1298 : fastSearch 0 9 [0, 4, 2, 7, 3, 1, 6, 5] = out1298 := by decide +kernel

def out1299 : List Schedule := []

theorem checked1299 : fastSearch 0 9 [4, 0, 7, 2, 3, 1, 6, 5] = out1299 := by decide +kernel

end MarkedDeterminantCoverage0
