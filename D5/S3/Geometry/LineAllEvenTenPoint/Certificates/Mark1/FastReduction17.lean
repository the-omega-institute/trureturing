/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction17
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction17.checked340
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out340 : List Schedule := []

theorem checked340 : fastSearch 1 11 [6, 4, 2, 1, 0, 7, 3, 5] = out340 := by decide +kernel

theorem next341 : fastNext 1 [0, 1, 2, 4, 6, 3, 7, 5] = [[[0, 1, 2], [4], [6], [3], [7], [5]], [[0], [1], [2, 4, 6], [3], [7], [5]], [[0, 1], [2, 4, 6], [3], [7], [5]], [[0, 1, 2, 4, 6], [3], [7], [5]], [[0], [1], [2, 4], [6], [3, 7], [5]], [[0, 1, 2, 4], [6], [3, 7], [5]], [[0], [1], [2], [4, 6], [3, 7], [5]], [[0, 1, 2], [4, 6], [3, 7], [5]], [[0], [1, 2, 4, 6], [3, 7], [5]], [[0, 1, 2, 4, 6], [3, 7], [5]]] := by decide +kernel

def out342 : List Schedule := []

theorem checked342 : fastSearch 1 12 [2, 1, 0, 4, 6, 3, 7, 5] = out342 := by decide +kernel

def out343 : List Schedule := []

theorem checked343 : fastSearch 1 10 [1, 4, 6, 0, 3, 2, 7, 5] = out343 := by decide +kernel

def out344 : List Schedule := []

theorem checked344 : fastSearch 1 9 [1, 6, 4, 2, 0, 7, 3, 5] = out344 := by decide +kernel

def out345 : List Schedule := []

theorem checked345 : fastSearch 1 9 [1, 6, 4, 0, 7, 2, 3, 5] = out345 := by decide +kernel

def out346 : List Schedule := []

theorem checked346 : fastSearch 1 9 [1, 4, 6, 7, 2, 0, 3, 5] = out346 := by decide +kernel

def out347 : List Schedule := []

theorem checked347 : fastSearch 1 9 [4, 1, 6, 7, 2, 0, 3, 5] = out347 := by decide +kernel

def out348 : List Schedule := []

theorem checked348 : fastSearch 1 9 [6, 4, 1, 7, 2, 0, 3, 5] = out348 := by decide +kernel

def out349 : List Schedule := []

theorem checked349 : fastSearch 1 9 [1, 6, 4, 0, 2, 7, 5, 3] = out349 := by decide +kernel

def out350 : List Schedule := []

theorem checked350 : fastSearch 1 9 [1, 4, 6, 2, 0, 7, 5, 3] = out350 := by decide +kernel

def out351 : List Schedule := []

theorem checked351 : fastSearch 1 9 [6, 4, 1, 2, 0, 7, 5, 3] = out351 := by decide +kernel

def out352 : List Schedule := []

theorem checked352 : fastSearch 1 9 [1, 4, 6, 0, 7, 2, 5, 3] = out352 := by decide +kernel

def out353 : List Schedule := []

theorem checked353 : fastSearch 1 9 [6, 4, 1, 0, 7, 2, 5, 3] = out353 := by decide +kernel

def out354 : List Schedule := []

theorem checked354 : fastSearch 1 9 [1, 6, 4, 7, 2, 0, 5, 3] = out354 := by decide +kernel

def out355 : List Schedule := []

theorem checked355 : fastSearch 1 9 [6, 4, 1, 7, 2, 0, 5, 3] = out355 := by decide +kernel

theorem next356 : fastNext 1 [1, 4, 6, 0, 2, 7, 3, 5] = [[[1], [4, 6], [0, 2], [7], [3], [5]], [[1], [4, 6], [0], [2, 7], [3], [5]], [[1], [4], [6], [0, 2, 7], [3], [5]], [[1, 4], [6], [0, 2, 7], [3], [5]], [[1, 4, 6], [0, 2, 7], [3], [5]], [[1], [4, 6], [0], [2], [7], [3, 5]], [[1], [4], [6], [0, 2], [7], [3, 5]], [[1, 4, 6], [0, 2], [7], [3, 5]], [[1], [4], [6], [0], [2, 7], [3, 5]], [[1, 4, 6], [0], [2, 7], [3, 5]], [[1], [4, 6], [0, 2, 7], [3, 5]], [[1, 4, 6], [0, 2, 7], [3, 5]]] := by decide +kernel

def out357 : List Schedule := []

theorem checked357 : fastSearch 1 10 [1, 4, 0, 6, 7, 3, 2, 5] = out357 := by decide +kernel

theorem next358 : fastNext 1 [1, 4, 0, 6, 2, 3, 7, 5] = [[[1], [4], [0, 6], [2, 3], [7], [5]], [[1], [4], [0, 6], [2], [3, 7], [5]], [[1], [4], [0], [6], [2, 3, 7], [5]], [[1, 4], [0], [6], [2, 3, 7], [5]]] := by decide +kernel

def out359 : List Schedule := []

theorem checked359 : fastSearch 1 10 [1, 4, 6, 2, 0, 7, 3, 5] = out359 := by decide +kernel

end MarkedDeterminantCoverage1
