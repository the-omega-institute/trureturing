/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction18
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction18.checked360
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out360 : List Schedule := []

theorem checked360 : fastSearch 0 10 [5, 2, 0, 1, 6, 7, 4, 3] = out360 := by decide +kernel

def out361 : List Schedule := []

theorem checked361 : fastSearch 0 10 [0, 5, 2, 6, 1, 7, 4, 3] = out361 := by decide +kernel

def out362 : List Schedule := []

theorem checked362 : fastSearch 0 10 [5, 2, 0, 6, 1, 7, 4, 3] = out362 := by decide +kernel

theorem next363 : fastNext 0 [0, 2, 5, 1, 6, 3, 4, 7] = [[[0], [2, 5], [1, 6], [3], [4], [7]], [[0], [2, 5], [1], [6], [3, 4], [7]], [[0], [2], [5], [1, 6], [3, 4], [7]], [[0, 2, 5], [1, 6], [3, 4], [7]], [[0], [2, 5], [1], [6], [3], [4, 7]], [[0], [2], [5], [1, 6], [3], [4, 7]], [[0, 2, 5], [1, 6], [3], [4, 7]], [[0], [2], [5], [1], [6], [3, 4, 7]], [[0, 2], [5], [1], [6], [3, 4, 7]], [[0, 2, 5], [1], [6], [3, 4, 7]], [[0], [2, 5], [1, 6], [3, 4, 7]], [[0, 2, 5], [1, 6], [3, 4, 7]]] := by decide +kernel

def out364 : List Schedule := []

theorem checked364 : fastSearch 0 10 [0, 5, 2, 3, 1, 6, 7, 4] = out364 := by decide +kernel

def out365 : List Schedule := []

theorem checked365 : fastSearch 0 10 [0, 2, 5, 6, 3, 1, 7, 4] = out365 := by decide +kernel

def out366 : List Schedule := []

theorem checked366 : fastSearch 0 10 [2, 0, 5, 6, 3, 1, 7, 4] = out366 := by decide +kernel

def out367 : List Schedule := []

theorem checked367 : fastSearch 0 10 [5, 2, 0, 6, 3, 1, 7, 4] = out367 := by decide +kernel

def out368 : List Schedule := []

theorem checked368 : fastSearch 0 10 [0, 5, 2, 1, 3, 7, 6, 4] = out368 := by decide +kernel

def out369 : List Schedule := []

theorem checked369 : fastSearch 0 10 [5, 2, 0, 3, 1, 7, 6, 4] = out369 := by decide +kernel

def out370 : List Schedule := []

theorem checked370 : fastSearch 0 10 [0, 2, 5, 1, 7, 6, 3, 4] = out370 := by decide +kernel

def out371 : List Schedule := []

theorem checked371 : fastSearch 0 10 [2, 0, 5, 1, 7, 6, 3, 4] = out371 := by decide +kernel

def out372 : List Schedule := []

theorem checked372 : fastSearch 0 10 [5, 2, 0, 1, 7, 6, 3, 4] = out372 := by decide +kernel

def out373 : List Schedule := []

theorem checked373 : fastSearch 0 10 [2, 0, 5, 7, 6, 3, 1, 4] = out373 := by decide +kernel

def out374 : List Schedule := []

theorem checked374 : fastSearch 0 10 [5, 2, 0, 7, 6, 3, 1, 4] = out374 := by decide +kernel

theorem next375 : fastNext 0 [0, 2, 5, 1, 3, 6, 7, 4] = [[[0], [2, 5], [1, 3], [6], [7], [4]], [[0], [2, 5], [1], [3, 6], [7], [4]], [[0], [2], [5], [1, 3, 6], [7], [4]], [[0, 2], [5], [1, 3, 6], [7], [4]], [[0, 2, 5], [1, 3, 6], [7], [4]], [[0], [2, 5], [1], [3], [6, 7], [4]], [[0], [2], [5], [1, 3], [6, 7], [4]], [[0, 2, 5], [1, 3], [6, 7], [4]], [[0], [2], [5], [1], [3, 6, 7], [4]], [[0, 2], [5], [1], [3, 6, 7], [4]], [[0, 2, 5], [1], [3, 6, 7], [4]], [[0, 2], [5], [1, 3, 6, 7], [4]], [[0, 2, 5], [1, 3, 6, 7], [4]]] := by decide +kernel

def out376 : List Schedule := []

theorem checked376 : fastSearch 0 10 [0, 2, 6, 5, 1, 3, 7, 4] = out376 := by decide +kernel

def out377 : List Schedule := []

theorem checked377 : fastSearch 0 10 [2, 0, 6, 5, 1, 3, 7, 4] = out377 := by decide +kernel

def out378 : List Schedule := []

theorem checked378 : fastSearch 0 9 [0, 5, 2, 1, 7, 6, 3, 4] = out378 := by decide +kernel

def out379 : List Schedule := []

theorem checked379 : fastSearch 0 9 [0, 2, 5, 7, 6, 1, 3, 4] = out379 := by decide +kernel

end MarkedDeterminantCoverage0
