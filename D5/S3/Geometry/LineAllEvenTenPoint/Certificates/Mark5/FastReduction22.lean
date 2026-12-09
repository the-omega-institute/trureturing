/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction22
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction22.checked440
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out440 : List Schedule := []

theorem checked440 : fastSearch 5 11 [2, 0, 3, 1, 7, 5, 4, 6] = out440 := by decide +kernel

def out441 : List Schedule := []

theorem checked441 : fastSearch 5 11 [2, 3, 0, 7, 5, 4, 1, 6] = out441 := by decide +kernel

theorem next442 : fastNext 5 [2, 0, 3, 1, 4, 5, 7, 6] = [[[2], [0, 3], [1, 4], [5], [7], [6]], [[2], [0], [3], [1], [4, 5, 7], [6]], [[2], [0, 3], [1, 4, 5, 7], [6]]] := by decide +kernel

def out443 : List Schedule := []

theorem checked443 : fastSearch 5 11 [4, 2, 0, 3, 1, 5, 7, 6] = out443 := by decide +kernel

def out444 : List Schedule := []

theorem checked444 : fastSearch 5 11 [4, 2, 0, 3, 5, 1, 7, 6] = out444 := by decide +kernel

def out445 : List Schedule := []

theorem checked445 : fastSearch 5 11 [4, 2, 0, 3, 1, 7, 5, 6] = out445 := by decide +kernel

def out446 : List Schedule := []

theorem checked446 : fastSearch 5 10 [4, 2, 0, 3, 7, 5, 1, 6] = out446 := by decide +kernel

def out447 : List Schedule := []

theorem checked447 : fastSearch 5 10 [2, 0, 4, 7, 3, 5, 1, 6] = out447 := by decide +kernel

def out448 : List Schedule := []

theorem checked448 : fastSearch 5 10 [0, 4, 2, 7, 3, 5, 1, 6] = out448 := by decide +kernel

def out449 : List Schedule := []

theorem checked449 : fastSearch 5 10 [2, 0, 4, 3, 7, 5, 6, 1] = out449 := by decide +kernel

def out450 : List Schedule := []

theorem checked450 : fastSearch 5 10 [0, 4, 2, 3, 7, 5, 6, 1] = out450 := by decide +kernel

def out451 : List Schedule := []

theorem checked451 : fastSearch 5 10 [0, 2, 4, 7, 3, 5, 6, 1] = out451 := by decide +kernel

def out452 : List Schedule := []

theorem checked452 : fastSearch 5 10 [4, 2, 0, 7, 3, 5, 6, 1] = out452 := by decide +kernel

theorem next453 : fastNext 5 [0, 2, 4, 3, 7, 5, 1, 6] = [[[0, 2, 4], [3], [7], [5], [1], [6]], [[0, 2], [4], [3, 7], [5], [1], [6]], [[0], [2, 4], [3, 7], [5], [1], [6]], [[0, 2], [4], [3], [7], [5], [1, 6]], [[0], [2, 4], [3], [7], [5], [1, 6]], [[0], [2], [4], [3, 7], [5], [1, 6]], [[0, 2, 4], [3, 7], [5], [1, 6]]] := by decide +kernel

def out454 : List Schedule := []

theorem checked454 : fastSearch 5 11 [4, 2, 0, 3, 7, 5, 1, 6] = out454 := by decide +kernel

theorem next455 : fastNext 5 [0, 2, 4, 3, 1, 5, 7, 6] = [[[0, 2, 4], [3], [1], [5], [7], [6]], [[0, 2, 4], [3], [1, 5], [7], [6]], [[0, 2, 4], [3], [1], [5, 7], [6]], [[0], [2], [4], [3], [1, 5, 7], [6]], [[0, 2, 4], [3], [1, 5, 7], [6]]] := by decide +kernel

def out456 : List Schedule := []

theorem checked456 : fastSearch 5 12 [2, 0, 5, 4, 3, 1, 7, 6] = out456 := by decide +kernel

def out457 : List Schedule := []

theorem checked457 : fastSearch 5 11 [2, 0, 4, 3, 7, 1, 5, 6] = out457 := by decide +kernel

def out458 : List Schedule := []

theorem checked458 : fastSearch 5 11 [0, 4, 2, 3, 7, 1, 5, 6] = out458 := by decide +kernel

def out459 : List Schedule := []

theorem checked459 : fastSearch 5 11 [4, 2, 0, 3, 1, 7, 6, 5] = out459 := by decide +kernel

end MarkedDeterminantCoverage5
