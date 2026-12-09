/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction18
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction18.checked360
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out360 : List Schedule := []

theorem checked360 : fastSearch 1 10 [4, 1, 6, 2, 0, 7, 3, 5] = out360 := by decide +kernel

def out361 : List Schedule := []

theorem checked361 : fastSearch 1 10 [1, 4, 2, 0, 7, 6, 3, 5] = out361 := by decide +kernel

def out362 : List Schedule := []

theorem checked362 : fastSearch 1 10 [1, 4, 0, 7, 6, 2, 3, 5] = out362 := by decide +kernel

def out363 : List Schedule := []

theorem checked363 : fastSearch 1 10 [4, 1, 7, 6, 2, 0, 3, 5] = out363 := by decide +kernel

def out364 : List Schedule := []

theorem checked364 : fastSearch 1 10 [1, 4, 2, 0, 6, 7, 5, 3] = out364 := by decide +kernel

def out365 : List Schedule := []

theorem checked365 : fastSearch 1 10 [1, 4, 0, 6, 2, 7, 5, 3] = out365 := by decide +kernel

def out366 : List Schedule := []

theorem checked366 : fastSearch 1 10 [1, 4, 0, 2, 7, 6, 5, 3] = out366 := by decide +kernel

def out367 : List Schedule := []

theorem checked367 : fastSearch 1 10 [4, 1, 2, 0, 7, 6, 5, 3] = out367 := by decide +kernel

def out368 : List Schedule := []

theorem checked368 : fastSearch 1 10 [4, 1, 7, 6, 2, 0, 5, 3] = out368 := by decide +kernel

theorem next369 : fastNext 1 [1, 4, 0, 2, 6, 7, 3, 5] = [[[1], [4], [0, 2, 6], [7], [3], [5]], [[1, 4], [0, 2, 6], [7], [3], [5]], [[1], [4], [0, 2], [6, 7], [3], [5]], [[1], [4], [0], [2, 6, 7], [3], [5]], [[1, 4], [0], [2, 6, 7], [3], [5]], [[1, 4], [0, 2, 6, 7], [3], [5]], [[1], [4], [0, 2], [6], [7], [3, 5]], [[1], [4], [0], [2, 6], [7], [3, 5]], [[1], [4], [0], [2], [6, 7], [3, 5]], [[1, 4], [0, 2], [6, 7], [3, 5]], [[1, 4], [0, 2, 6, 7], [3, 5]]] := by decide +kernel

def out370 : List Schedule := []

theorem checked370 : fastSearch 1 10 [1, 6, 4, 0, 2, 7, 3, 5] = out370 := by decide +kernel

def out371 : List Schedule := []

theorem checked371 : fastSearch 1 9 [1, 4, 7, 6, 0, 2, 3, 5] = out371 := by decide +kernel

def out372 : List Schedule := []

theorem checked372 : fastSearch 1 9 [4, 1, 7, 6, 0, 2, 3, 5] = out372 := by decide +kernel

def out373 : List Schedule := []

theorem checked373 : fastSearch 1 9 [1, 4, 6, 0, 7, 3, 2, 5] = out373 := by decide +kernel

def out374 : List Schedule := []

theorem checked374 : fastSearch 1 9 [1, 4, 0, 7, 6, 3, 2, 5] = out374 := by decide +kernel

def out375 : List Schedule := []

theorem checked375 : fastSearch 1 9 [1, 4, 0, 7, 6, 2, 5, 3] = out375 := by decide +kernel

def out376 : List Schedule := []

theorem checked376 : fastSearch 1 9 [1, 4, 0, 6, 7, 5, 3, 2] = out376 := by decide +kernel

def out377 : List Schedule := []

theorem checked377 : fastSearch 1 9 [4, 1, 0, 6, 7, 5, 3, 2] = out377 := by decide +kernel

def out378 : List Schedule := []

theorem checked378 : fastSearch 1 9 [1, 4, 7, 6, 0, 5, 3, 2] = out378 := by decide +kernel

def out379 : List Schedule := []

theorem checked379 : fastSearch 1 9 [4, 1, 7, 6, 0, 5, 3, 2] = out379 := by decide +kernel

end MarkedDeterminantCoverage1
