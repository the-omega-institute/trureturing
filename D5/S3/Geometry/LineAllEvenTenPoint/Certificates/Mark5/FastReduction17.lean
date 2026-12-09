/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction17
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction17.checked340
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out340 : List Schedule := []

theorem checked340 : fastSearch 5 11 [4, 0, 3, 1, 6, 2, 5, 7] = out340 := by decide +kernel

def out341 : List Schedule := []

theorem checked341 : fastSearch 5 11 [4, 0, 1, 6, 3, 2, 5, 7] = out341 := by decide +kernel

def out342 : List Schedule := []

theorem checked342 : fastSearch 5 11 [0, 4, 6, 3, 1, 2, 5, 7] = out342 := by decide +kernel

def out343 : List Schedule := []

theorem checked343 : fastSearch 5 11 [0, 4, 6, 3, 1, 5, 2, 7] = out343 := by decide +kernel

def out344 : List Schedule := []

theorem checked344 : fastSearch 5 11 [0, 4, 6, 3, 1, 2, 7, 5] = out344 := by decide +kernel

def out345 : List Schedule := []

theorem checked345 : fastSearch 5 11 [0, 4, 1, 3, 6, 7, 5, 2] = out345 := by decide +kernel

def out346 : List Schedule := []

theorem checked346 : fastSearch 5 11 [4, 0, 3, 1, 6, 7, 5, 2] = out346 := by decide +kernel

def out347 : List Schedule := []

theorem checked347 : fastSearch 5 11 [4, 0, 1, 6, 3, 7, 5, 2] = out347 := by decide +kernel

def out348 : List Schedule := []

theorem checked348 : fastSearch 5 11 [0, 4, 6, 3, 1, 7, 5, 2] = out348 := by decide +kernel

def out349 : List Schedule := []

theorem checked349 : fastSearch 5 11 [4, 0, 6, 3, 1, 7, 5, 2] = out349 := by decide +kernel

theorem next350 : fastNext 5 [0, 4, 1, 3, 6, 2, 5, 7] = [[[0, 4], [1, 3], [6], [2], [5], [7]], [[0, 4], [1], [3, 6], [2], [5], [7]], [[0], [4], [1, 3, 6], [2], [5], [7]], [[0], [4], [1, 3, 6], [2, 5], [7]], [[0], [4], [1, 3, 6], [2], [5, 7]], [[0], [4], [1], [3], [6], [2, 5, 7]], [[0, 4], [1, 3], [6], [2, 5, 7]], [[0, 4], [1], [3, 6], [2, 5, 7]], [[0], [4], [1, 3, 6], [2, 5, 7]], [[0, 4], [1, 3, 6], [2, 5, 7]]] := by decide +kernel

def out351 : List Schedule := []

theorem checked351 : fastSearch 5 12 [4, 1, 0, 3, 2, 6, 7, 5] = out351 := by decide +kernel

theorem next352 : fastNext 5 [0, 1, 4, 3, 2, 6, 5, 7] = [[[0, 1, 4], [3], [2], [6], [5], [7]], [[0, 1], [4], [3], [2, 6], [5], [7]], [[0], [1, 4], [3], [2, 6], [5], [7]], [[0, 1, 4], [3], [2], [6], [5, 7]]] := by decide +kernel

def out353 : List Schedule := []

theorem checked353 : fastSearch 5 13 [0, 4, 3, 2, 1, 6, 5, 7] = out353 := by decide +kernel

def out354 : List Schedule := []

theorem checked354 : fastSearch 5 13 [4, 3, 2, 1, 0, 6, 5, 7] = out354 := by decide +kernel

def out355 : List Schedule := []

theorem checked355 : fastSearch 5 11 [1, 6, 2, 0, 3, 5, 4, 7] = out355 := by decide +kernel

def out356 : List Schedule := [[[[1], [6], [2], [0, 5], [3, 4, 7]], [[1, 6], [2], [5], [0, 7], [4], [3]], [[6], [1, 2, 5, 7], [0, 4], [3]], [[6], [7], [5], [2], [1, 4], [0, 3]], [[6], [7], [5], [2, 4], [1, 3], [0]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

theorem checked356 : fastSearch 5 11 [1, 6, 2, 0, 5, 3, 4, 7] = out356 := by decide +kernel

def out357 : List Schedule := []

theorem checked357 : fastSearch 5 11 [1, 2, 0, 6, 3, 5, 7, 4] = out357 := by decide +kernel

def out358 : List Schedule := []

theorem checked358 : fastSearch 5 11 [1, 0, 6, 2, 3, 5, 7, 4] = out358 := by decide +kernel

theorem next359 : fastNext 5 [1, 0, 2, 6, 3, 5, 4, 7] = [[[1], [0, 2, 6], [3], [5], [4], [7]], [[1], [0, 2, 6], [3, 5], [4], [7]], [[1], [0, 2], [6], [3], [5], [4, 7]], [[1], [0], [2, 6], [3], [5], [4, 7]]] := by decide +kernel

end MarkedDeterminantCoverage5
