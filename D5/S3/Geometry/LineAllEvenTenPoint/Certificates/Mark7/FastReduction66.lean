/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction66
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction66.checked1320
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1320 : List Schedule := []

theorem checked1320 : fastSearch 7 11 [1, 6, 2, 0, 4, 3, 5, 7] = out1320 := by decide +kernel

def out1321 : List Schedule := []

theorem checked1321 : fastSearch 7 11 [1, 2, 0, 6, 4, 5, 3, 7] = out1321 := by decide +kernel

def out1322 : List Schedule := []

theorem checked1322 : fastSearch 7 11 [1, 0, 6, 2, 4, 5, 3, 7] = out1322 := by decide +kernel

def out1323 : List Schedule := []

theorem checked1323 : fastSearch 7 11 [1, 6, 2, 0, 4, 3, 7, 5] = out1323 := by decide +kernel

def out1324 : List Schedule := []

theorem checked1324 : fastSearch 7 11 [1, 6, 2, 0, 4, 7, 5, 3] = out1324 := by decide +kernel

theorem next1325 : fastNext 7 [1, 0, 2, 6, 4, 3, 5, 7] = [[[1], [0, 2, 6], [4], [3], [5], [7]], [[1], [0, 2], [6], [4], [3, 5], [7]], [[1], [0], [2, 6], [4], [3, 5], [7]], [[1], [0, 2, 6], [4], [3], [5, 7]], [[1], [0, 2, 6], [4], [3, 5, 7]]] := by decide +kernel

def out1326 : List Schedule := []

theorem checked1326 : fastSearch 7 12 [1, 6, 4, 3, 2, 0, 5, 7] = out1326 := by decide +kernel

def out1327 : List Schedule := []

theorem checked1327 : fastSearch 7 12 [1, 3, 2, 0, 4, 6, 7, 5] = out1327 := by decide +kernel

def out1328 : List Schedule := []

theorem checked1328 : fastSearch 7 12 [1, 0, 4, 3, 2, 6, 7, 5] = out1328 := by decide +kernel

def out1329 : List Schedule := []

theorem checked1329 : fastSearch 7 12 [1, 4, 3, 2, 0, 6, 7, 5] = out1329 := by decide +kernel

def out1330 : List Schedule := []

theorem checked1330 : fastSearch 7 12 [1, 0, 2, 6, 4, 3, 7, 5] = out1330 := by decide +kernel

def out1331 : List Schedule := []

theorem checked1331 : fastSearch 7 12 [1, 0, 6, 4, 3, 2, 7, 5] = out1331 := by decide +kernel

def out1332 : List Schedule := []

theorem checked1332 : fastSearch 7 12 [1, 6, 4, 3, 2, 0, 7, 5] = out1332 := by decide +kernel

theorem next1333 : fastNext 7 [1, 0, 2, 3, 4, 6, 5, 7] = [[[1], [0, 2, 3], [4], [6], [5], [7]], [[1], [0, 2], [3, 4], [6], [5], [7]], [[1], [0], [2, 3, 4], [6], [5], [7]], [[1], [0, 2], [3], [4, 6], [5], [7]], [[1], [0], [2, 3], [4, 6], [5], [7]], [[1], [0], [2], [3, 4, 6], [5], [7]], [[1], [0, 2, 3, 4, 6], [5], [7]], [[1], [0, 2, 3], [4], [6], [5, 7]], [[1], [0], [2, 3, 4], [6], [5, 7]], [[1], [0, 2, 3, 4], [6], [5, 7]], [[1], [0], [2], [3, 4, 6], [5, 7]], [[1], [0], [2, 3, 4, 6], [5, 7]], [[1], [0, 2, 3, 4, 6], [5, 7]]] := by decide +kernel

def out1334 : List Schedule := []

theorem checked1334 : fastSearch 7 10 [3, 2, 4, 0, 1, 6, 5, 7] = out1334 := by decide +kernel

def out1335 : List Schedule := []

theorem checked1335 : fastSearch 7 10 [3, 2, 0, 4, 6, 1, 5, 7] = out1335 := by decide +kernel

def out1336 : List Schedule := []

theorem checked1336 : fastSearch 7 9 [4, 3, 2, 0, 6, 1, 5, 7] = out1336 := by decide +kernel

def out1337 : List Schedule := []

theorem checked1337 : fastSearch 7 9 [3, 2, 4, 6, 0, 1, 5, 7] = out1337 := by decide +kernel

def out1338 : List Schedule := []

theorem checked1338 : fastSearch 7 9 [2, 4, 3, 6, 0, 1, 5, 7] = out1338 := by decide +kernel

def out1339 : List Schedule := []

theorem checked1339 : fastSearch 7 9 [3, 2, 4, 0, 6, 5, 1, 7] = out1339 := by decide +kernel

end MarkedDeterminantCoverage7
