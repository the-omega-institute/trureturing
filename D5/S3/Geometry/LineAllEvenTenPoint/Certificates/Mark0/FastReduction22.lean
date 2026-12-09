/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction22
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction22.next440
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next440 : fastNext 0 [0, 2, 1, 5, 3, 4, 7, 6] = [[[0], [2], [1, 5], [3, 4], [7], [6]], [[0], [2], [1, 5], [3], [4, 7], [6]], [[0], [2], [1], [5], [3, 4, 7], [6]], [[0, 2], [1], [5], [3, 4, 7], [6]]] := by decide +kernel

def out441 : List Schedule := []

theorem checked441 : fastSearch 0 12 [0, 2, 1, 3, 5, 7, 6, 4] = out441 := by decide +kernel

def out442 : List Schedule := []

theorem checked442 : fastSearch 0 12 [2, 0, 1, 3, 5, 7, 6, 4] = out442 := by decide +kernel

def out443 : List Schedule := []

theorem checked443 : fastSearch 0 12 [0, 2, 5, 3, 1, 7, 6, 4] = out443 := by decide +kernel

def out444 : List Schedule := []

theorem checked444 : fastSearch 0 12 [2, 0, 5, 3, 1, 7, 6, 4] = out444 := by decide +kernel

theorem next445 : fastNext 0 [0, 2, 1, 3, 5, 4, 6, 7] = [[[0], [2], [1, 3, 5], [4], [6], [7]], [[0, 2], [1, 3, 5], [4], [6], [7]], [[0], [2], [1, 3], [5], [4, 6], [7]], [[0], [2], [1], [3, 5], [4, 6], [7]], [[0], [2], [1, 3], [5], [4], [6, 7]], [[0], [2], [1], [3, 5], [4], [6, 7]], [[0], [2], [1], [3], [5], [4, 6, 7]], [[0, 2], [1], [3], [5], [4, 6, 7]], [[0], [2], [1, 3, 5], [4, 6, 7]], [[0, 2], [1, 3, 5], [4, 6, 7]]] := by decide +kernel

def out446 : List Schedule := []

theorem checked446 : fastSearch 0 10 [0, 5, 3, 4, 1, 2, 6, 7] = out446 := by decide +kernel

def out447 : List Schedule := []

theorem checked447 : fastSearch 0 10 [0, 5, 3, 1, 4, 6, 2, 7] = out447 := by decide +kernel

def out448 : List Schedule := []

theorem checked448 : fastSearch 0 10 [0, 3, 5, 4, 1, 6, 2, 7] = out448 := by decide +kernel

def out449 : List Schedule := []

theorem checked449 : fastSearch 0 10 [5, 3, 0, 4, 1, 6, 2, 7] = out449 := by decide +kernel

def out450 : List Schedule := []

theorem checked450 : fastSearch 0 10 [0, 5, 3, 1, 4, 2, 7, 6] = out450 := by decide +kernel

def out451 : List Schedule := []

theorem checked451 : fastSearch 0 10 [0, 3, 5, 4, 1, 2, 7, 6] = out451 := by decide +kernel

def out452 : List Schedule := []

theorem checked452 : fastSearch 0 10 [5, 3, 0, 4, 1, 2, 7, 6] = out452 := by decide +kernel

def out453 : List Schedule := []

theorem checked453 : fastSearch 0 10 [0, 3, 5, 1, 4, 7, 6, 2] = out453 := by decide +kernel

def out454 : List Schedule := []

theorem checked454 : fastSearch 0 10 [3, 0, 5, 1, 4, 7, 6, 2] = out454 := by decide +kernel

def out455 : List Schedule := []

theorem checked455 : fastSearch 0 10 [5, 3, 0, 1, 4, 7, 6, 2] = out455 := by decide +kernel

def out456 : List Schedule := []

theorem checked456 : fastSearch 0 10 [0, 5, 3, 4, 1, 7, 6, 2] = out456 := by decide +kernel

def out457 : List Schedule := []

theorem checked457 : fastSearch 0 10 [5, 3, 0, 4, 1, 7, 6, 2] = out457 := by decide +kernel

theorem next458 : fastNext 0 [0, 3, 5, 1, 4, 2, 6, 7] = [[[0], [3, 5], [1, 4], [2], [6], [7]], [[0], [3, 5], [1], [4], [2, 6], [7]], [[0], [3], [5], [1, 4], [2, 6], [7]], [[0, 3, 5], [1, 4], [2, 6], [7]], [[0], [3, 5], [1], [4], [2], [6, 7]], [[0], [3], [5], [1, 4], [2], [6, 7]], [[0, 3, 5], [1, 4], [2], [6, 7]], [[0], [3], [5], [1], [4], [2, 6, 7]], [[0, 3], [5], [1], [4], [2, 6, 7]], [[0, 3, 5], [1], [4], [2, 6, 7]], [[0], [3, 5], [1, 4], [2, 6, 7]], [[0, 3, 5], [1, 4], [2, 6, 7]]] := by decide +kernel

def out459 : List Schedule := []

theorem checked459 : fastSearch 0 10 [0, 5, 3, 2, 1, 6, 4, 7] = out459 := by decide +kernel

end MarkedDeterminantCoverage0
