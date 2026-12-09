/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction17
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction17.checked340
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out340 : List Schedule := []

theorem checked340 : fastSearch 7 11 [2, 1, 0, 5, 4, 7, 6, 3] = out340 := by decide +kernel

def out341 : List Schedule := []

theorem checked341 : fastSearch 7 11 [1, 2, 5, 4, 0, 7, 6, 3] = out341 := by decide +kernel

def out342 : List Schedule := []

theorem checked342 : fastSearch 7 11 [2, 1, 5, 4, 0, 7, 6, 3] = out342 := by decide +kernel

theorem next343 : fastNext 7 [1, 2, 0, 4, 5, 3, 6, 7] = [[[1, 2], [0, 4], [5], [3], [6], [7]], [[1, 2], [0], [4, 5], [3], [6], [7]], [[1], [2], [0, 4, 5], [3], [6], [7]], [[1, 2], [0], [4], [5], [3, 6], [7]], [[1], [2], [0, 4], [5], [3, 6], [7]], [[1], [2], [0], [4, 5], [3, 6], [7]], [[1, 2], [0, 4, 5], [3, 6], [7]], [[1], [2], [0, 4, 5], [3], [6, 7]], [[1, 2], [0, 4], [5], [3, 6, 7]], [[1, 2], [0], [4, 5], [3, 6, 7]], [[1], [2], [0, 4, 5], [3, 6, 7]], [[1, 2], [0, 4, 5], [3, 6, 7]]] := by decide +kernel

def out344 : List Schedule := []

theorem checked344 : fastSearch 7 9 [4, 5, 1, 2, 0, 3, 6, 7] = out344 := by decide +kernel

def out345 : List Schedule := []

theorem checked345 : fastSearch 7 9 [4, 5, 1, 0, 3, 2, 6, 7] = out345 := by decide +kernel

def out346 : List Schedule := []

theorem checked346 : fastSearch 7 9 [4, 1, 5, 3, 2, 0, 6, 7] = out346 := by decide +kernel

def out347 : List Schedule := []

theorem checked347 : fastSearch 7 9 [4, 5, 1, 0, 2, 6, 3, 7] = out347 := by decide +kernel

def out348 : List Schedule := []

theorem checked348 : fastSearch 7 9 [4, 1, 5, 0, 6, 3, 2, 7] = out348 := by decide +kernel

def out349 : List Schedule := []

theorem checked349 : fastSearch 7 9 [4, 1, 5, 3, 2, 0, 7, 6] = out349 := by decide +kernel

def out350 : List Schedule := []

theorem checked350 : fastSearch 7 9 [4, 5, 1, 2, 0, 7, 6, 3] = out350 := by decide +kernel

def out351 : List Schedule := []

theorem checked351 : fastSearch 7 9 [4, 5, 1, 0, 7, 6, 3, 2] = out351 := by decide +kernel

def out352 : List Schedule := []

theorem checked352 : fastSearch 7 9 [4, 1, 5, 7, 6, 3, 2, 0] = out352 := by decide +kernel

def out353 : List Schedule := []

theorem checked353 : fastSearch 7 9 [4, 5, 1, 7, 6, 3, 2, 0] = out353 := by decide +kernel

theorem next354 : fastNext 7 [4, 1, 5, 0, 2, 3, 6, 7] = [[[4], [1, 5], [0, 2], [3], [6], [7]], [[4], [1, 5], [0], [2, 3], [6], [7]], [[4], [1], [5], [0, 2, 3], [6], [7]], [[4], [1, 5], [0], [2], [3, 6], [7]], [[4], [1], [5], [0, 2], [3, 6], [7]], [[4], [1], [5], [0], [2, 3, 6], [7]], [[4], [1], [5], [0, 2, 3], [6, 7]], [[4], [1, 5], [0, 2], [3, 6, 7]], [[4], [1, 5], [0], [2, 3, 6, 7]], [[4], [1], [5], [0, 2, 3, 6, 7]], [[4], [1, 5], [0, 2, 3, 6, 7]]] := by decide +kernel

def out355 : List Schedule := []

theorem checked355 : fastSearch 7 10 [4, 1, 0, 5, 3, 2, 6, 7] = out355 := by decide +kernel

def out356 : List Schedule := []

theorem checked356 : fastSearch 7 10 [1, 4, 5, 0, 3, 2, 6, 7] = out356 := by decide +kernel

def out357 : List Schedule := []

theorem checked357 : fastSearch 7 10 [4, 1, 0, 5, 2, 6, 3, 7] = out357 := by decide +kernel

def out358 : List Schedule := []

theorem checked358 : fastSearch 7 9 [5, 4, 1, 0, 2, 6, 3, 7] = out358 := by decide +kernel

def out359 : List Schedule := []

theorem checked359 : fastSearch 7 9 [1, 5, 4, 2, 0, 6, 3, 7] = out359 := by decide +kernel

end MarkedDeterminantCoverage7
