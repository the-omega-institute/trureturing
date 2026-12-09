/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction18
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction18.checked360
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out360 : List Schedule := []

theorem checked360 : fastSearch 2 10 [6, 1, 2, 5, 3, 0, 7, 4] = out360 := by decide +kernel

theorem next361 : fastNext 2 [1, 6, 2, 0, 3, 5, 4, 7] = [[[1, 6], [2], [0, 3], [5], [4], [7]], [[1, 6], [2], [0], [3, 5], [4], [7]], [[1], [6], [2], [0, 3, 5], [4], [7]], [[1, 6], [2], [0], [3], [5], [4, 7]], [[1], [6], [2], [0, 3], [5], [4, 7]], [[1], [6], [2], [0], [3, 5], [4, 7]], [[1, 6], [2], [0, 3, 5], [4, 7]]] := by decide +kernel

def out362 : List Schedule := []

theorem checked362 : fastSearch 2 11 [1, 0, 2, 6, 5, 3, 7, 4] = out362 := by decide +kernel

def out363 : List Schedule := []

theorem checked363 : fastSearch 2 11 [1, 6, 2, 0, 5, 3, 7, 4] = out363 := by decide +kernel

theorem next364 : fastNext 2 [1, 0, 2, 6, 3, 5, 4, 7] = [[[1], [0, 2, 6], [3], [5], [4], [7]], [[1], [0], [2], [6], [3, 5], [4, 7]], [[1], [0, 2, 6], [3, 5], [4, 7]]] := by decide +kernel

def out365 : List Schedule := []

theorem checked365 : fastSearch 2 12 [6, 3, 2, 1, 0, 5, 4, 7] = out365 := by decide +kernel

def out366 : List Schedule := []

theorem checked366 : fastSearch 2 12 [1, 0, 2, 3, 6, 5, 7, 4] = out366 := by decide +kernel

def out367 : List Schedule := []

theorem checked367 : fastSearch 2 12 [3, 2, 1, 0, 6, 5, 7, 4] = out367 := by decide +kernel

def out368 : List Schedule := []

theorem checked368 : fastSearch 2 11 [0, 6, 2, 1, 3, 5, 7, 4] = out368 := by decide +kernel

def out369 : List Schedule := []

theorem checked369 : fastSearch 2 11 [6, 2, 1, 0, 5, 3, 7, 4] = out369 := by decide +kernel

def out370 : List Schedule := []

theorem checked370 : fastSearch 2 11 [1, 0, 2, 6, 3, 7, 5, 4] = out370 := by decide +kernel

def out371 : List Schedule := []

theorem checked371 : fastSearch 2 11 [6, 2, 1, 0, 3, 7, 5, 4] = out371 := by decide +kernel

def out372 : List Schedule := []

theorem checked372 : fastSearch 2 11 [0, 1, 2, 6, 7, 5, 3, 4] = out372 := by decide +kernel

def out373 : List Schedule := []

theorem checked373 : fastSearch 2 11 [0, 2, 1, 6, 7, 5, 3, 4] = out373 := by decide +kernel

def out374 : List Schedule := []

theorem checked374 : fastSearch 2 11 [2, 1, 0, 6, 7, 5, 3, 4] = out374 := by decide +kernel

def out375 : List Schedule := []

theorem checked375 : fastSearch 2 11 [0, 1, 6, 2, 7, 5, 3, 4] = out375 := by decide +kernel

def out376 : List Schedule := []

theorem checked376 : fastSearch 2 11 [0, 6, 2, 1, 7, 5, 3, 4] = out376 := by decide +kernel

def out377 : List Schedule := []

theorem checked377 : fastSearch 2 11 [6, 2, 1, 0, 7, 5, 3, 4] = out377 := by decide +kernel

theorem next378 : fastNext 2 [0, 1, 2, 6, 3, 5, 7, 4] = [[[0], [1, 2, 6], [3], [5], [7], [4]], [[0, 1], [2], [6], [3, 5], [7], [4]], [[0, 1, 2, 6], [3, 5], [7], [4]], [[0, 1], [2], [6], [3], [5, 7], [4]], [[0, 1, 2, 6], [3], [5, 7], [4]], [[0], [1], [2], [6], [3, 5, 7], [4]], [[0], [1, 2], [6], [3, 5, 7], [4]], [[0, 1, 2], [6], [3, 5, 7], [4]], [[0], [1], [2, 6], [3, 5, 7], [4]], [[0], [1, 2, 6], [3, 5, 7], [4]], [[0, 1, 2, 6], [3, 5, 7], [4]]] := by decide +kernel

def out379 : List Schedule := []

theorem checked379 : fastSearch 2 11 [2, 1, 6, 0, 5, 3, 7, 4] = out379 := by decide +kernel

end MarkedDeterminantCoverage2
