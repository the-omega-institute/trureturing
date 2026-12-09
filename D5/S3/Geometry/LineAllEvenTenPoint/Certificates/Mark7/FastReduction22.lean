/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction22
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction22.checked440
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out440 : List Schedule := []

theorem checked440 : fastSearch 7 10 [2, 1, 4, 6, 0, 7, 5, 3] = out440 := by decide +kernel

def out441 : List Schedule := []

theorem checked441 : fastSearch 7 10 [1, 4, 2, 6, 0, 7, 5, 3] = out441 := by decide +kernel

def out442 : List Schedule := []

theorem checked442 : fastSearch 7 10 [4, 2, 1, 6, 0, 7, 5, 3] = out442 := by decide +kernel

theorem next443 : fastNext 7 [1, 2, 4, 0, 6, 3, 5, 7] = [[[1, 2, 4], [0], [6], [3], [5], [7]], [[1, 2], [4], [0, 6], [3], [5], [7]], [[1], [2, 4], [0, 6], [3], [5], [7]], [[1, 2], [4], [0], [6], [3, 5], [7]], [[1], [2, 4], [0], [6], [3, 5], [7]], [[1], [2], [4], [0, 6], [3, 5], [7]], [[1, 2, 4], [0, 6], [3, 5], [7]], [[1, 2, 4], [0], [6], [3], [5, 7]], [[1, 2, 4], [0], [6], [3, 5, 7]], [[1, 2], [4], [0, 6], [3, 5, 7]], [[1], [2, 4], [0, 6], [3, 5, 7]], [[1, 2, 4], [0, 6], [3, 5, 7]]] := by decide +kernel

def out444 : List Schedule := []

theorem checked444 : fastSearch 7 11 [2, 1, 4, 0, 6, 3, 7, 5] = out444 := by decide +kernel

theorem next445 : fastNext 7 [1, 2, 0, 4, 3, 6, 5, 7] = [[[1, 2], [0, 4], [3], [6], [5], [7]], [[1, 2], [0], [4], [3, 6], [5], [7]], [[1], [2], [0, 4], [3, 6], [5], [7]], [[1, 2], [0, 4], [3, 6], [5, 7]]] := by decide +kernel

def out446 : List Schedule := []

theorem checked446 : fastSearch 7 10 [4, 1, 3, 0, 2, 6, 5, 7] = out446 := by decide +kernel

def out447 : List Schedule := []

theorem checked447 : fastSearch 7 10 [4, 1, 0, 3, 6, 2, 5, 7] = out447 := by decide +kernel

def out448 : List Schedule := []

theorem checked448 : fastSearch 7 10 [4, 1, 3, 0, 6, 2, 7, 5] = out448 := by decide +kernel

theorem next449 : fastNext 7 [1, 4, 0, 3, 2, 6, 5, 7] = [[[1, 4], [0, 3], [2], [6], [5], [7]], [[1, 4], [0], [3], [2, 6], [5], [7]], [[1], [4], [0, 3], [2, 6], [5], [7]], [[1, 4], [0, 3], [2, 6], [5, 7]]] := by decide +kernel

def out450 : List Schedule := []

theorem checked450 : fastSearch 7 10 [4, 1, 2, 0, 6, 3, 5, 7] = out450 := by decide +kernel

def out451 : List Schedule := []

theorem checked451 : fastSearch 7 10 [4, 1, 0, 6, 2, 3, 5, 7] = out451 := by decide +kernel

def out452 : List Schedule := []

theorem checked452 : fastSearch 7 10 [1, 4, 6, 2, 0, 3, 5, 7] = out452 := by decide +kernel

def out453 : List Schedule := []

theorem checked453 : fastSearch 7 10 [1, 4, 0, 6, 2, 5, 3, 7] = out453 := by decide +kernel

def out454 : List Schedule := []

theorem checked454 : fastSearch 7 10 [4, 1, 6, 2, 0, 5, 3, 7] = out454 := by decide +kernel

def out455 : List Schedule := []

theorem checked455 : fastSearch 7 10 [1, 4, 6, 2, 0, 3, 7, 5] = out455 := by decide +kernel

def out456 : List Schedule := []

theorem checked456 : fastSearch 7 10 [4, 1, 2, 0, 6, 7, 5, 3] = out456 := by decide +kernel

def out457 : List Schedule := []

theorem checked457 : fastSearch 7 10 [4, 1, 0, 6, 2, 7, 5, 3] = out457 := by decide +kernel

def out458 : List Schedule := []

theorem checked458 : fastSearch 7 10 [1, 4, 6, 2, 0, 7, 5, 3] = out458 := by decide +kernel

def out459 : List Schedule := []

theorem checked459 : fastSearch 7 10 [4, 1, 6, 2, 0, 7, 5, 3] = out459 := by decide +kernel

end MarkedDeterminantCoverage7
