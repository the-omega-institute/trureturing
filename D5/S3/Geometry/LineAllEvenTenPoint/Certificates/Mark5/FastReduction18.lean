/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction18
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction18.checked360
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out360 : List Schedule := []

theorem checked360 : fastSearch 5 11 [2, 0, 6, 1, 3, 5, 4, 7] = out360 := by decide +kernel

def out361 : List Schedule := []

theorem checked361 : fastSearch 5 11 [2, 0, 1, 6, 3, 5, 7, 4] = out361 := by decide +kernel

def out362 : List Schedule := []

theorem checked362 : fastSearch 5 11 [0, 2, 6, 1, 3, 5, 7, 4] = out362 := by decide +kernel

def out363 : List Schedule := []

theorem checked363 : fastSearch 5 11 [2, 0, 6, 1, 5, 3, 7, 4] = out363 := by decide +kernel

theorem next364 : fastNext 5 [0, 2, 1, 6, 3, 5, 4, 7] = [[[0, 2], [1, 6], [3], [5], [4], [7]], [[0, 2], [1], [6], [3], [5], [4, 7]], [[0], [2], [1, 6], [3], [5], [4, 7]], [[0, 2], [1, 6], [3, 5], [4, 7]]] := by decide +kernel

def out365 : List Schedule := []

theorem checked365 : fastSearch 5 12 [0, 1, 6, 3, 2, 5, 4, 7] = out365 := by decide +kernel

def out366 : List Schedule := []

theorem checked366 : fastSearch 5 12 [6, 3, 2, 1, 0, 5, 4, 7] = out366 := by decide +kernel

def out367 : List Schedule := []

theorem checked367 : fastSearch 5 12 [1, 0, 2, 3, 6, 5, 7, 4] = out367 := by decide +kernel

def out368 : List Schedule := []

theorem checked368 : fastSearch 5 11 [2, 0, 3, 1, 6, 5, 7, 4] = out368 := by decide +kernel

def out369 : List Schedule := []

theorem checked369 : fastSearch 5 11 [0, 2, 6, 3, 1, 5, 7, 4] = out369 := by decide +kernel

def out370 : List Schedule := []

theorem checked370 : fastSearch 5 11 [0, 2, 6, 3, 1, 7, 5, 4] = out370 := by decide +kernel

theorem next371 : fastNext 5 [0, 2, 1, 3, 6, 5, 7, 4] = [[[0, 2], [1, 3], [6], [5], [7], [4]], [[0, 2], [1], [3, 6], [5], [7], [4]], [[0], [2], [1, 3, 6], [5], [7], [4]], [[0], [2], [1, 3, 6], [5, 7], [4]]] := by decide +kernel

def out372 : List Schedule := []

theorem checked372 : fastSearch 5 11 [3, 1, 0, 2, 6, 5, 7, 4] = out372 := by decide +kernel

def out373 : List Schedule := [[[[0, 3], [1, 6], [2], [5], [7], [4]], [[3], [0, 6], [1, 2, 5, 7], [4]], [[3], [6], [0, 7], [5], [2], [1, 4]], [[3, 6, 7], [0, 5], [2], [4], [1]], [[7], [6], [3, 5], [0, 2, 4], [1]], [[7], [6], [5], [3, 4], [2], [0, 1]]]]

theorem checked373 : fastSearch 5 11 [0, 3, 1, 6, 2, 5, 7, 4] = out373 := by decide +kernel

def out374 : List Schedule := []

theorem checked374 : fastSearch 5 11 [3, 1, 0, 2, 6, 7, 5, 4] = out374 := by decide +kernel

theorem next375 : fastNext 5 [0, 1, 3, 2, 6, 5, 7, 4] = [[[0, 1, 3], [2], [6], [5], [7], [4]], [[0, 1], [3], [2, 6], [5], [7], [4]], [[0], [1, 3], [2, 6], [5], [7], [4]], [[0, 1, 3], [2], [6], [5, 7], [4]]] := by decide +kernel

def out376 : List Schedule := []

theorem checked376 : fastSearch 5 11 [2, 1, 0, 6, 3, 5, 7, 4] = out376 := by decide +kernel

def out377 : List Schedule := []

theorem checked377 : fastSearch 5 11 [0, 6, 2, 1, 3, 5, 7, 4] = out377 := by decide +kernel

def out378 : List Schedule := []

theorem checked378 : fastSearch 5 11 [2, 1, 0, 6, 5, 3, 7, 4] = out378 := by decide +kernel

def out379 : List Schedule := []

theorem checked379 : fastSearch 5 11 [0, 6, 2, 1, 5, 3, 7, 4] = out379 := by decide +kernel

end MarkedDeterminantCoverage5
