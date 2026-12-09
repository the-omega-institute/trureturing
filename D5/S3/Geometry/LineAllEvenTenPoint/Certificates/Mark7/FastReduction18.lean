/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction18
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction18.checked360
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out360 : List Schedule := []

theorem checked360 : fastSearch 7 9 [4, 1, 5, 0, 6, 2, 3, 7] = out360 := by decide +kernel

def out361 : List Schedule := []

theorem checked361 : fastSearch 7 9 [1, 5, 4, 0, 6, 2, 3, 7] = out361 := by decide +kernel

def out362 : List Schedule := []

theorem checked362 : fastSearch 7 9 [1, 4, 5, 6, 2, 0, 3, 7] = out362 := by decide +kernel

def out363 : List Schedule := []

theorem checked363 : fastSearch 7 9 [5, 4, 1, 6, 2, 0, 3, 7] = out363 := by decide +kernel

def out364 : List Schedule := []

theorem checked364 : fastSearch 7 9 [5, 4, 1, 0, 2, 6, 7, 3] = out364 := by decide +kernel

def out365 : List Schedule := []

theorem checked365 : fastSearch 7 9 [1, 4, 5, 6, 2, 0, 7, 3] = out365 := by decide +kernel

def out366 : List Schedule := []

theorem checked366 : fastSearch 7 9 [5, 4, 1, 6, 2, 0, 7, 3] = out366 := by decide +kernel

theorem next367 : fastNext 7 [1, 4, 5, 0, 2, 6, 3, 7] = [[[1, 4, 5], [0], [2], [6], [3], [7]], [[1, 4], [5], [0, 2], [6], [3], [7]], [[1], [4, 5], [0, 2], [6], [3], [7]], [[1, 4], [5], [0], [2, 6], [3], [7]], [[1], [4, 5], [0], [2, 6], [3], [7]], [[1], [4], [5], [0, 2, 6], [3], [7]], [[1, 4, 5], [0, 2, 6], [3], [7]], [[1, 4, 5], [0], [2], [6], [3, 7]], [[1], [4], [5], [0, 2, 6], [3, 7]], [[1, 4, 5], [0, 2, 6], [3, 7]]] := by decide +kernel

def out368 : List Schedule := []

theorem checked368 : fastSearch 7 10 [1, 4, 0, 5, 6, 3, 2, 7] = out368 := by decide +kernel

def out369 : List Schedule := []

theorem checked369 : fastSearch 7 10 [4, 1, 5, 0, 6, 3, 2, 7] = out369 := by decide +kernel

def out370 : List Schedule := []

theorem checked370 : fastSearch 7 10 [4, 1, 5, 0, 3, 2, 7, 6] = out370 := by decide +kernel

def out371 : List Schedule := []

theorem checked371 : fastSearch 7 10 [4, 1, 5, 0, 2, 7, 6, 3] = out371 := by decide +kernel

def out372 : List Schedule := []

theorem checked372 : fastSearch 7 10 [4, 1, 0, 5, 7, 6, 3, 2] = out372 := by decide +kernel

def out373 : List Schedule := []

theorem checked373 : fastSearch 7 10 [1, 4, 5, 0, 7, 6, 3, 2] = out373 := by decide +kernel

def out374 : List Schedule := []

theorem checked374 : fastSearch 7 10 [4, 1, 5, 0, 7, 6, 3, 2] = out374 := by decide +kernel

theorem next375 : fastNext 7 [1, 4, 0, 5, 2, 3, 6, 7] = [[[1, 4], [0, 5], [2], [3], [6], [7]], [[1, 4], [0], [5], [2, 3], [6], [7]], [[1], [4], [0, 5], [2, 3], [6], [7]], [[1, 4], [0], [5], [2], [3, 6], [7]], [[1], [4], [0, 5], [2], [3, 6], [7]], [[1], [4], [0], [5], [2, 3, 6], [7]], [[1, 4], [0, 5], [2, 3, 6], [7]], [[1, 4], [0, 5], [2, 3], [6, 7]], [[1, 4], [0, 5], [2], [3, 6, 7]], [[1, 4], [0], [5], [2, 3, 6, 7]], [[1], [4], [0, 5], [2, 3, 6, 7]], [[1, 4], [0, 5], [2, 3, 6, 7]]] := by decide +kernel

def out376 : List Schedule := []

theorem checked376 : fastSearch 7 10 [4, 1, 2, 0, 5, 6, 3, 7] = out376 := by decide +kernel

def out377 : List Schedule := []

theorem checked377 : fastSearch 7 10 [1, 4, 5, 2, 0, 6, 3, 7] = out377 := by decide +kernel

def out378 : List Schedule := []

theorem checked378 : fastSearch 7 10 [4, 1, 0, 2, 6, 5, 3, 7] = out378 := by decide +kernel

def out379 : List Schedule := []

theorem checked379 : fastSearch 7 10 [1, 4, 0, 6, 5, 2, 3, 7] = out379 := by decide +kernel

end MarkedDeterminantCoverage7
