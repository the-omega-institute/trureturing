/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction17
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction17.next340
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next340 : fastNext 2 [2, 1, 4, 6, 0, 3, 7, 5] = [[[2], [1, 4, 6], [0], [3], [7], [5]], [[2], [1, 4], [6], [0, 3], [7], [5]], [[2], [1], [4, 6], [0, 3], [7], [5]], [[2], [1, 4], [6], [0], [3, 7], [5]], [[2], [1], [4, 6], [0], [3, 7], [5]], [[2], [1], [4], [6], [0, 3, 7], [5]], [[2], [1, 4, 6], [0, 3, 7], [5]]] := by decide +kernel

def out341 : List Schedule := []

theorem checked341 : fastSearch 2 11 [2, 1, 4, 0, 6, 7, 5, 3] = out341 := by decide +kernel

def out342 : List Schedule := []

theorem checked342 : fastSearch 2 11 [2, 4, 1, 6, 0, 7, 5, 3] = out342 := by decide +kernel

theorem next343 : fastNext 2 [2, 1, 4, 0, 6, 3, 5, 7] = [[[2], [1, 4], [0, 6], [3], [5], [7]], [[2], [1, 4], [0], [6], [3, 5], [7]], [[2], [1], [4], [0, 6], [3, 5], [7]], [[2], [1, 4], [0], [6], [3], [5, 7]], [[2], [1], [4], [0, 6], [3], [5, 7]], [[2], [1], [4], [0], [6], [3, 5, 7]], [[2], [1, 4], [0, 6], [3, 5, 7]]] := by decide +kernel

def out344 : List Schedule := []

theorem checked344 : fastSearch 2 11 [2, 4, 1, 3, 0, 6, 7, 5] = out344 := by decide +kernel

def out345 : List Schedule := []

theorem checked345 : fastSearch 2 11 [2, 1, 4, 6, 3, 0, 7, 5] = out345 := by decide +kernel

def out346 : List Schedule := []

theorem checked346 : fastSearch 2 11 [2, 4, 1, 0, 3, 7, 6, 5] = out346 := by decide +kernel

def out347 : List Schedule := []

theorem checked347 : fastSearch 2 11 [2, 1, 4, 3, 0, 7, 6, 5] = out347 := by decide +kernel

def out348 : List Schedule := []

theorem checked348 : fastSearch 2 11 [2, 1, 4, 0, 7, 6, 3, 5] = out348 := by decide +kernel

theorem next349 : fastNext 2 [2, 1, 4, 0, 3, 6, 7, 5] = [[[2], [1, 4], [0, 3], [6], [7], [5]], [[2], [1, 4], [0], [3, 6], [7], [5]], [[2], [1], [4], [0, 3, 6], [7], [5]], [[2], [1, 4], [0], [3], [6, 7], [5]], [[2], [1], [4], [0, 3], [6, 7], [5]], [[2], [1], [4], [0], [3, 6, 7], [5]]] := by decide +kernel

theorem next350 : fastNext 2 [2, 1, 0, 4, 3, 6, 5, 7] = [[[2], [1], [0, 4], [3, 6], [5], [7]], [[2], [1], [0, 4], [3], [6], [5, 7]], [[2], [1], [0], [4], [3, 6], [5, 7]]] := by decide +kernel

def out351 : List Schedule := []

theorem checked351 : fastSearch 2 13 [1, 0, 4, 3, 2, 6, 5, 7] = out351 := by decide +kernel

def out352 : List Schedule := [[[[0, 4], [3], [2], [1, 6], [5], [7]], [[4], [0], [3], [2, 6], [1, 5, 7]], [[4], [0, 3, 6], [2, 7], [5], [1]], [[4, 6], [3], [0, 7], [2], [5], [1]], [[6], [4], [3], [7], [0, 2, 5], [1]], [[6], [4], [3, 7], [5], [2], [0, 1]], [[6], [4, 7], [3, 5], [2], [1], [0]], [[6, 7], [4, 5], [3], [2], [1], [0]]]]

theorem checked352 : fastSearch 2 13 [0, 4, 3, 2, 1, 6, 5, 7] = out352 := by decide +kernel

def out353 : List Schedule := []

theorem checked353 : fastSearch 2 13 [4, 3, 2, 1, 0, 6, 5, 7] = out353 := by decide +kernel

def out354 : List Schedule := []

theorem checked354 : fastSearch 2 10 [6, 1, 2, 3, 0, 5, 4, 7] = out354 := by decide +kernel

def out355 : List Schedule := []

theorem checked355 : fastSearch 2 10 [6, 1, 2, 0, 5, 3, 4, 7] = out355 := by decide +kernel

def out356 : List Schedule := []

theorem checked356 : fastSearch 2 10 [1, 6, 2, 5, 3, 0, 4, 7] = out356 := by decide +kernel

def out357 : List Schedule := []

theorem checked357 : fastSearch 2 10 [6, 1, 2, 0, 3, 5, 7, 4] = out357 := by decide +kernel

def out358 : List Schedule := []

theorem checked358 : fastSearch 2 10 [1, 6, 2, 3, 0, 5, 7, 4] = out358 := by decide +kernel

def out359 : List Schedule := []

theorem checked359 : fastSearch 2 10 [1, 6, 2, 0, 5, 3, 7, 4] = out359 := by decide +kernel

end MarkedDeterminantCoverage2
