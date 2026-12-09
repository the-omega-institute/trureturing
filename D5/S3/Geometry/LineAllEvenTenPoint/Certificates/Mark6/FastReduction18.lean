/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction18
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction18.checked360
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out360 : List Schedule := []

theorem checked360 : fastSearch 6 12 [1, 5, 3, 2, 0, 4, 7, 6] = out360 := by decide +kernel

def out361 : List Schedule := []

theorem checked361 : fastSearch 6 12 [1, 0, 2, 3, 5, 7, 6, 4] = out361 := by decide +kernel

def out362 : List Schedule := []

theorem checked362 : fastSearch 6 12 [1, 3, 2, 0, 5, 7, 6, 4] = out362 := by decide +kernel

def out363 : List Schedule := []

theorem checked363 : fastSearch 6 12 [1, 2, 0, 5, 3, 7, 6, 4] = out363 := by decide +kernel

def out364 : List Schedule := []

theorem checked364 : fastSearch 6 12 [1, 0, 5, 3, 2, 7, 6, 4] = out364 := by decide +kernel

def out365 : List Schedule := []

theorem checked365 : fastSearch 6 12 [1, 5, 3, 2, 0, 7, 6, 4] = out365 := by decide +kernel

theorem next366 : fastNext 6 [1, 0, 2, 3, 5, 4, 6, 7] = [[[1], [0, 2, 3], [5], [4], [6], [7]], [[1], [0, 2], [3, 5], [4], [6], [7]], [[1], [0], [2, 3, 5], [4], [6], [7]], [[1], [0, 2, 3], [5], [4, 6], [7]], [[1], [0], [2, 3, 5], [4, 6], [7]], [[1], [0, 2, 3, 5], [4, 6], [7]], [[1], [0, 2, 3], [5], [4], [6, 7]], [[1], [0], [2, 3, 5], [4], [6, 7]], [[1], [0, 2, 3, 5], [4], [6, 7]], [[1], [0], [2], [3], [5], [4, 6, 7]], [[1], [0, 2, 3], [5], [4, 6, 7]], [[1], [0, 2], [3, 5], [4, 6, 7]], [[1], [0], [2, 3, 5], [4, 6, 7]], [[1], [0, 2, 3, 5], [4, 6, 7]]] := by decide +kernel

def out367 : List Schedule := []

theorem checked367 : fastSearch 6 10 [3, 2, 5, 0, 1, 4, 6, 7] = out367 := by decide +kernel

def out368 : List Schedule := []

theorem checked368 : fastSearch 6 10 [3, 2, 0, 5, 4, 1, 6, 7] = out368 := by decide +kernel

def out369 : List Schedule := []

theorem checked369 : fastSearch 6 10 [2, 3, 5, 0, 4, 1, 6, 7] = out369 := by decide +kernel

def out370 : List Schedule := []

theorem checked370 : fastSearch 6 10 [3, 2, 5, 0, 6, 4, 1, 7] = out370 := by decide +kernel

def out371 : List Schedule := []

theorem checked371 : fastSearch 6 10 [3, 2, 5, 0, 4, 1, 7, 6] = out371 := by decide +kernel

def out372 : List Schedule := []

theorem checked372 : fastSearch 6 10 [2, 3, 0, 5, 1, 7, 6, 4] = out372 := by decide +kernel

def out373 : List Schedule := []

theorem checked373 : fastSearch 6 10 [3, 2, 5, 0, 1, 7, 6, 4] = out373 := by decide +kernel

def out374 : List Schedule := []

theorem checked374 : fastSearch 6 10 [3, 2, 0, 5, 7, 6, 4, 1] = out374 := by decide +kernel

def out375 : List Schedule := []

theorem checked375 : fastSearch 6 10 [2, 3, 5, 0, 7, 6, 4, 1] = out375 := by decide +kernel

def out376 : List Schedule := []

theorem checked376 : fastSearch 6 10 [3, 2, 5, 0, 7, 6, 4, 1] = out376 := by decide +kernel

theorem next377 : fastNext 6 [2, 3, 0, 5, 1, 4, 6, 7] = [[[2, 3], [0, 5], [1], [4], [6], [7]], [[2, 3], [0], [5], [1, 4], [6], [7]], [[2], [3], [0, 5], [1, 4], [6], [7]], [[2, 3], [0, 5], [1, 4, 6], [7]], [[2, 3], [0, 5], [1, 4], [6, 7]], [[2], [3], [0], [5], [1], [4, 6, 7]], [[2, 3], [0, 5], [1], [4, 6, 7]], [[2, 3], [0], [5], [1, 4, 6, 7]], [[2], [3], [0, 5], [1, 4, 6, 7]], [[2, 3], [0, 5], [1, 4, 6, 7]]] := by decide +kernel

def out378 : List Schedule := []

theorem checked378 : fastSearch 6 11 [2, 0, 3, 1, 5, 7, 6, 4] = out378 := by decide +kernel

def out379 : List Schedule := []

theorem checked379 : fastSearch 6 11 [2, 3, 0, 5, 1, 7, 6, 4] = out379 := by decide +kernel

end MarkedDeterminantCoverage6
