/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction22
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction22.checked440
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out440 : List Schedule := []

theorem checked440 : fastSearch 1 11 [1, 3, 0, 6, 2, 5, 7, 4] = out440 := by decide +kernel

def out441 : List Schedule := []

theorem checked441 : fastSearch 1 11 [1, 3, 0, 2, 6, 7, 5, 4] = out441 := by decide +kernel

def out442 : List Schedule := []

theorem checked442 : fastSearch 1 11 [1, 0, 3, 6, 2, 7, 5, 4] = out442 := by decide +kernel

theorem next443 : fastNext 1 [1, 0, 3, 2, 6, 5, 7, 4] = [[[1], [0, 3], [2, 6], [5], [7], [4]], [[1], [0, 3], [2], [6], [5, 7], [4]], [[1], [0], [3], [2, 6], [5, 7], [4]]] := by decide +kernel

def out444 : List Schedule := []

theorem checked444 : fastSearch 1 11 [1, 6, 2, 0, 3, 5, 7, 4] = out444 := by decide +kernel

def out445 : List Schedule := []

theorem checked445 : fastSearch 1 10 [1, 6, 0, 5, 2, 3, 7, 4] = out445 := by decide +kernel

def out446 : List Schedule := []

theorem checked446 : fastSearch 1 10 [1, 6, 0, 2, 5, 7, 3, 4] = out446 := by decide +kernel

def out447 : List Schedule := []

theorem checked447 : fastSearch 1 10 [1, 0, 6, 5, 2, 7, 3, 4] = out447 := by decide +kernel

theorem next448 : fastNext 1 [1, 0, 6, 2, 5, 3, 7, 4] = [[[1], [0, 6], [2, 5], [3], [7], [4]], [[1], [0, 6], [2], [5], [3, 7], [4]], [[1], [0], [6], [2, 5], [3, 7], [4]]] := by decide +kernel

def out449 : List Schedule := []

theorem checked449 : fastSearch 1 11 [1, 0, 6, 2, 3, 7, 5, 4] = out449 := by decide +kernel

def out450 : List Schedule := []

theorem checked450 : fastSearch 1 11 [1, 6, 2, 0, 7, 5, 3, 4] = out450 := by decide +kernel

theorem next451 : fastNext 1 [1, 0, 2, 6, 3, 5, 7, 4] = [[[1], [0, 2, 6], [3], [5], [7], [4]], [[1], [0, 2], [6], [3, 5], [7], [4]], [[1], [0], [2, 6], [3, 5], [7], [4]], [[1], [0, 2], [6], [3], [5, 7], [4]], [[1], [0], [2, 6], [3], [5, 7], [4]], [[1], [0], [2], [6], [3, 5, 7], [4]], [[1], [0, 2, 6], [3, 5, 7], [4]]] := by decide +kernel

theorem next452 : fastNext 1 [1, 0, 2, 3, 6, 5, 4, 7] = [[[1], [0, 2, 3], [6], [5], [4], [7]], [[1], [0, 2], [3, 6], [5], [4], [7]], [[1], [0], [2, 3, 6], [5], [4], [7]], [[1], [0, 2], [3], [6], [5], [4, 7]], [[1], [0], [2, 3], [6], [5], [4, 7]], [[1], [0], [2], [3, 6], [5], [4, 7]]] := by decide +kernel

def out453 : List Schedule := []

theorem checked453 : fastSearch 1 13 [0, 2, 1, 3, 6, 5, 4, 7] = out453 := by decide +kernel

def out454 : List Schedule := []

theorem checked454 : fastSearch 1 13 [2, 1, 0, 3, 6, 5, 4, 7] = out454 := by decide +kernel

def out455 : List Schedule := []

theorem checked455 : fastSearch 1 13 [0, 3, 2, 1, 6, 5, 4, 7] = out455 := by decide +kernel

def out456 : List Schedule := []

theorem checked456 : fastSearch 1 13 [3, 2, 1, 0, 6, 5, 4, 7] = out456 := by decide +kernel

def out457 : List Schedule := []

theorem checked457 : fastSearch 1 13 [1, 0, 2, 6, 5, 4, 3, 7] = out457 := by decide +kernel

def out458 : List Schedule := []

theorem checked458 : fastSearch 1 13 [0, 2, 1, 6, 5, 4, 3, 7] = out458 := by decide +kernel

def out459 : List Schedule := []

theorem checked459 : fastSearch 1 13 [2, 1, 0, 6, 5, 4, 3, 7] = out459 := by decide +kernel

end MarkedDeterminantCoverage1
