/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction22
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction22.next440
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next440 : fastNext 6 [3, 0, 5, 1, 2, 4, 6, 7] = [[[3], [0, 5], [1, 2], [4], [6], [7]], [[3], [0, 5], [1], [2, 4], [6], [7]], [[3], [0], [5], [1, 2, 4], [6], [7]], [[3], [0, 5], [1, 2, 4, 6], [7]], [[3], [0], [5], [1, 2, 4], [6, 7]], [[3], [0], [5], [1], [2], [4, 6, 7]], [[3], [0, 5], [1, 2], [4, 6, 7]], [[3], [0, 5], [1], [2, 4, 6, 7]], [[3], [0], [5], [1, 2, 4, 6, 7]], [[3], [0, 5], [1, 2, 4, 6, 7]]] := by decide +kernel

def out441 : List Schedule := []

theorem checked441 : fastSearch 6 11 [3, 0, 1, 5, 4, 2, 6, 7] = out441 := by decide +kernel

def out442 : List Schedule := []

theorem checked442 : fastSearch 6 10 [5, 3, 0, 1, 4, 2, 6, 7] = out442 := by decide +kernel

def out443 : List Schedule := []

theorem checked443 : fastSearch 6 10 [3, 0, 5, 4, 1, 2, 6, 7] = out443 := by decide +kernel

def out444 : List Schedule := []

theorem checked444 : fastSearch 6 10 [0, 5, 3, 4, 1, 2, 6, 7] = out444 := by decide +kernel

def out445 : List Schedule := []

theorem checked445 : fastSearch 6 10 [5, 3, 0, 1, 4, 6, 2, 7] = out445 := by decide +kernel

def out446 : List Schedule := []

theorem checked446 : fastSearch 6 10 [5, 3, 0, 1, 4, 2, 7, 6] = out446 := by decide +kernel

def out447 : List Schedule := []

theorem checked447 : fastSearch 6 10 [0, 3, 5, 1, 4, 7, 6, 2] = out447 := by decide +kernel

def out448 : List Schedule := []

theorem checked448 : fastSearch 6 10 [5, 3, 0, 1, 4, 7, 6, 2] = out448 := by decide +kernel

def out449 : List Schedule := []

theorem checked449 : fastSearch 6 10 [3, 0, 5, 4, 1, 7, 6, 2] = out449 := by decide +kernel

def out450 : List Schedule := []

theorem checked450 : fastSearch 6 10 [0, 5, 3, 4, 1, 7, 6, 2] = out450 := by decide +kernel

def out451 : List Schedule := []

theorem checked451 : fastSearch 6 10 [5, 3, 0, 4, 1, 7, 6, 2] = out451 := by decide +kernel

theorem next452 : fastNext 6 [0, 3, 5, 1, 4, 2, 6, 7] = [[[0, 3, 5], [1], [4], [2], [6], [7]], [[0, 3], [5], [1, 4], [2], [6], [7]], [[0], [3, 5], [1, 4], [2], [6], [7]], [[0, 3, 5], [1], [4], [2, 6], [7]], [[0, 3, 5], [1], [4], [2], [6, 7]], [[0], [3], [5], [1], [4], [2, 6, 7]], [[0, 3, 5], [1], [4], [2, 6, 7]], [[0, 3], [5], [1, 4], [2, 6, 7]], [[0], [3, 5], [1, 4], [2, 6, 7]], [[0, 3, 5], [1, 4], [2, 6, 7]]] := by decide +kernel

def out453 : List Schedule := []

theorem checked453 : fastSearch 6 11 [3, 0, 5, 1, 6, 4, 2, 7] = out453 := by decide +kernel

def out454 : List Schedule := []

theorem checked454 : fastSearch 6 10 [3, 5, 0, 4, 1, 2, 7, 6] = out454 := by decide +kernel

def out455 : List Schedule := []

theorem checked455 : fastSearch 6 10 [3, 5, 0, 1, 4, 7, 2, 6] = out455 := by decide +kernel

def out456 : List Schedule := []

theorem checked456 : fastSearch 6 10 [3, 0, 5, 4, 1, 7, 2, 6] = out456 := by decide +kernel

theorem next457 : fastNext 6 [3, 0, 5, 1, 4, 2, 7, 6] = [[[3], [0, 5], [1, 4], [2], [7], [6]], [[3], [0, 5], [1], [4], [2, 7], [6]], [[3], [0], [5], [1, 4], [2, 7], [6]]] := by decide +kernel

def out458 : List Schedule := []

theorem checked458 : fastSearch 6 11 [0, 3, 1, 5, 2, 7, 6, 4] = out458 := by decide +kernel

def out459 : List Schedule := []

theorem checked459 : fastSearch 6 11 [3, 0, 5, 1, 2, 7, 6, 4] = out459 := by decide +kernel

end MarkedDeterminantCoverage6
