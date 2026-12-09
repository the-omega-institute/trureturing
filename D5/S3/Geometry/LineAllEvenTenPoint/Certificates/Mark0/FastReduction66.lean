/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction66
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction66.checked1320
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1320 : List Schedule := []

theorem checked1320 : fastSearch 0 10 [0, 2, 4, 7, 1, 3, 6, 5] = out1320 := by decide +kernel

def out1321 : List Schedule := []

theorem checked1321 : fastSearch 0 10 [4, 2, 0, 7, 1, 3, 6, 5] = out1321 := by decide +kernel

def out1322 : List Schedule := []

theorem checked1322 : fastSearch 0 10 [0, 2, 4, 1, 7, 6, 5, 3] = out1322 := by decide +kernel

def out1323 : List Schedule := []

theorem checked1323 : fastSearch 0 10 [4, 2, 0, 1, 7, 6, 5, 3] = out1323 := by decide +kernel

def out1324 : List Schedule := []

theorem checked1324 : fastSearch 0 10 [0, 4, 2, 7, 1, 6, 5, 3] = out1324 := by decide +kernel

def out1325 : List Schedule := []

theorem checked1325 : fastSearch 0 10 [4, 2, 0, 7, 1, 6, 5, 3] = out1325 := by decide +kernel

theorem next1326 : fastNext 0 [0, 2, 4, 1, 7, 3, 5, 6] = [[[0], [2, 4], [1, 7], [3], [5], [6]], [[0], [2, 4], [1], [7], [3, 5], [6]], [[0], [2], [4], [1, 7], [3, 5], [6]], [[0, 2, 4], [1, 7], [3, 5], [6]], [[0], [2, 4], [1], [7], [3], [5, 6]], [[0], [2], [4], [1, 7], [3], [5, 6]], [[0, 2, 4], [1, 7], [3], [5, 6]], [[0], [2], [4], [1], [7], [3, 5, 6]], [[0, 2], [4], [1], [7], [3, 5, 6]], [[0, 2, 4], [1], [7], [3, 5, 6]], [[0], [2, 4], [1, 7], [3, 5, 6]], [[0, 2, 4], [1, 7], [3, 5, 6]]] := by decide +kernel

def out1327 : List Schedule := []

theorem checked1327 : fastSearch 0 10 [0, 2, 7, 4, 1, 3, 6, 5] = out1327 := by decide +kernel

def out1328 : List Schedule := []

theorem checked1328 : fastSearch 0 10 [2, 0, 7, 4, 1, 3, 6, 5] = out1328 := by decide +kernel

def out1329 : List Schedule := []

theorem checked1329 : fastSearch 0 10 [0, 2, 1, 7, 4, 6, 3, 5] = out1329 := by decide +kernel

theorem next1330 : fastNext 0 [0, 2, 1, 4, 7, 3, 6, 5] = [[[0], [2], [1, 4, 7], [3], [6], [5]], [[0, 2], [1, 4, 7], [3], [6], [5]], [[0], [2], [1, 4], [7], [3, 6], [5]], [[0], [2], [1], [4, 7], [3, 6], [5]]] := by decide +kernel

def out1331 : List Schedule := []

theorem checked1331 : fastSearch 0 11 [2, 0, 4, 1, 7, 3, 6, 5] = out1331 := by decide +kernel

theorem next1332 : fastNext 0 [0, 2, 1, 4, 3, 7, 5, 6] = [[[0], [2], [1, 4], [3, 7], [5], [6]], [[0], [2], [1, 4], [3], [7], [5, 6]], [[0], [2], [1], [4], [3, 7], [5, 6]], [[0, 2], [1, 4], [3, 7], [5, 6]]] := by decide +kernel

def out1333 : List Schedule := []

theorem checked1333 : fastSearch 0 11 [0, 2, 7, 3, 1, 5, 4, 6] = out1333 := by decide +kernel

def out1334 : List Schedule := []

theorem checked1334 : fastSearch 0 11 [2, 0, 7, 3, 1, 5, 4, 6] = out1334 := by decide +kernel

def out1335 : List Schedule := []

theorem checked1335 : fastSearch 0 11 [0, 2, 3, 1, 7, 5, 6, 4] = out1335 := by decide +kernel

def out1336 : List Schedule := []

theorem checked1336 : fastSearch 0 11 [0, 2, 1, 7, 3, 5, 6, 4] = out1336 := by decide +kernel

theorem next1337 : fastNext 0 [0, 2, 1, 3, 7, 5, 4, 6] = [[[0], [2], [1, 3, 7], [5], [4], [6]], [[0, 2], [1, 3, 7], [5], [4], [6]], [[0], [2], [1, 3], [7], [5], [4, 6]], [[0], [2], [1], [3, 7], [5], [4, 6]]] := by decide +kernel

def out1338 : List Schedule := []

theorem checked1338 : fastSearch 0 12 [2, 0, 1, 3, 7, 5, 4, 6] = out1338 := by decide +kernel

def out1339 : List Schedule := []

theorem checked1339 : fastSearch 0 12 [2, 0, 1, 7, 5, 4, 3, 6] = out1339 := by decide +kernel

end MarkedDeterminantCoverage0
