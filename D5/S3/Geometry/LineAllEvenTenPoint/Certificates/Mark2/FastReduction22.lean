/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction22
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction22.checked440
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out440 : List Schedule := []

theorem checked440 : fastSearch 2 11 [1, 2, 0, 7, 3, 5, 6, 4] = out440 := by decide +kernel

theorem next441 : fastNext 2 [1, 2, 0, 3, 7, 5, 4, 6] = [[[1], [2], [0, 3, 7], [5], [4], [6]], [[1, 2], [0, 3, 7], [5], [4], [6]], [[1], [2], [0, 3], [7], [5], [4, 6]], [[1], [2], [0], [3, 7], [5], [4, 6]]] := by decide +kernel

def out442 : List Schedule := []

theorem checked442 : fastSearch 2 12 [1, 0, 3, 2, 7, 5, 4, 6] = out442 := by decide +kernel

def out443 : List Schedule := []

theorem checked443 : fastSearch 2 12 [1, 3, 2, 0, 7, 5, 4, 6] = out443 := by decide +kernel

def out444 : List Schedule := []

theorem checked444 : fastSearch 2 12 [1, 2, 0, 7, 5, 4, 3, 6] = out444 := by decide +kernel

def out445 : List Schedule := []

theorem checked445 : fastSearch 2 12 [1, 0, 7, 5, 4, 3, 2, 6] = out445 := by decide +kernel

def out446 : List Schedule := []

theorem checked446 : fastSearch 2 12 [1, 7, 5, 4, 3, 2, 0, 6] = out446 := by decide +kernel

theorem next447 : fastNext 2 [1, 0, 2, 3, 4, 5, 7, 6] = [[[1], [0, 2, 3], [4], [5], [7], [6]], [[1], [0], [2], [3, 4, 5], [7], [6]], [[1], [0, 2], [3, 4, 5], [7], [6]], [[1], [0, 2, 3, 4, 5], [7], [6]], [[1], [0], [2], [3, 4], [5, 7], [6]], [[1], [0, 2, 3, 4], [5, 7], [6]], [[1], [0], [2], [3], [4, 5, 7], [6]], [[1], [0, 2], [3], [4, 5, 7], [6]], [[1], [0], [2, 3], [4, 5, 7], [6]], [[1], [0, 2, 3], [4, 5, 7], [6]], [[1], [0, 2], [3, 4, 5, 7], [6]], [[1], [0], [2, 3, 4, 5, 7], [6]], [[1], [0, 2, 3, 4, 5, 7], [6]]] := by decide +kernel

def out448 : List Schedule := []

theorem checked448 : fastSearch 2 13 [3, 2, 1, 0, 4, 5, 7, 6] = out448 := by decide +kernel

def out449 : List Schedule := []

theorem checked449 : fastSearch 2 11 [4, 0, 2, 3, 1, 5, 7, 6] = out449 := by decide +kernel

def out450 : List Schedule := [[[[4], [0], [2], [1, 5], [3, 7], [6]], [[4], [0], [2], [5], [1, 7], [3, 6]], [[4], [0, 2, 5, 7], [1, 6], [3]], [[4, 7], [5], [2], [0, 6], [1], [3]], [[7], [4], [5], [2, 6], [0, 1, 3]], [[7], [4, 5, 6], [2, 3], [1], [0]]]]

theorem checked450 : fastSearch 2 11 [4, 0, 2, 1, 5, 3, 7, 6] = out450 := by decide +kernel

def out451 : List Schedule := []

theorem checked451 : fastSearch 2 11 [0, 4, 2, 5, 3, 1, 7, 6] = out451 := by decide +kernel

def out452 : List Schedule := []

theorem checked452 : fastSearch 2 11 [4, 0, 2, 1, 3, 7, 5, 6] = out452 := by decide +kernel

def out453 : List Schedule := []

theorem checked453 : fastSearch 2 11 [0, 4, 2, 3, 1, 7, 5, 6] = out453 := by decide +kernel

def out454 : List Schedule := []

theorem checked454 : fastSearch 2 11 [0, 4, 2, 1, 7, 5, 3, 6] = out454 := by decide +kernel

theorem next455 : fastNext 2 [0, 4, 2, 1, 3, 5, 7, 6] = [[[0, 4], [2], [1, 3], [5], [7], [6]], [[0, 4], [2], [1], [3, 5], [7], [6]], [[0], [4], [2], [1, 3, 5], [7], [6]], [[0, 4], [2], [1], [3], [5, 7], [6]], [[0], [4], [2], [1, 3], [5, 7], [6]], [[0], [4], [2], [1], [3, 5, 7], [6]]] := by decide +kernel

def out456 : List Schedule := []

theorem checked456 : fastSearch 2 12 [4, 2, 1, 0, 5, 3, 7, 6] = out456 := by decide +kernel

def out457 : List Schedule := []

theorem checked457 : fastSearch 2 12 [4, 2, 1, 0, 3, 7, 5, 6] = out457 := by decide +kernel

def out458 : List Schedule := []

theorem checked458 : fastSearch 2 11 [1, 0, 2, 7, 4, 5, 3, 6] = out458 := by decide +kernel

def out459 : List Schedule := []

theorem checked459 : fastSearch 2 11 [7, 4, 2, 1, 0, 5, 3, 6] = out459 := by decide +kernel

end MarkedDeterminantCoverage2
