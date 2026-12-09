/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction24
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction24.checked480
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out480 : List Schedule := []

theorem checked480 : fastSearch 1 10 [0, 1, 4, 7, 3, 2, 6, 5] = out480 := by decide +kernel

def out481 : List Schedule := []

theorem checked481 : fastSearch 1 10 [4, 1, 0, 7, 3, 2, 6, 5] = out481 := by decide +kernel

def out482 : List Schedule := []

theorem checked482 : fastSearch 1 10 [0, 1, 4, 3, 7, 6, 5, 2] = out482 := by decide +kernel

def out483 : List Schedule := []

theorem checked483 : fastSearch 1 10 [1, 0, 4, 3, 7, 6, 5, 2] = out483 := by decide +kernel

def out484 : List Schedule := []

theorem checked484 : fastSearch 1 10 [0, 4, 1, 3, 7, 6, 5, 2] = out484 := by decide +kernel

def out485 : List Schedule := []

theorem checked485 : fastSearch 1 10 [4, 1, 0, 3, 7, 6, 5, 2] = out485 := by decide +kernel

def out486 : List Schedule := []

theorem checked486 : fastSearch 1 10 [4, 1, 0, 7, 3, 6, 5, 2] = out486 := by decide +kernel

theorem next487 : fastNext 1 [0, 1, 4, 3, 7, 2, 5, 6] = [[[0, 1, 4], [3], [7], [2], [5], [6]], [[0], [1], [4], [3, 7], [2, 5], [6]], [[0, 1, 4], [3, 7], [2, 5], [6]], [[0], [1], [4], [3, 7], [2], [5, 6]], [[0, 1, 4], [3, 7], [2], [5, 6]], [[0], [1], [4], [3], [7], [2, 5, 6]], [[0, 1], [4], [3], [7], [2, 5, 6]], [[0], [1, 4], [3], [7], [2, 5, 6]], [[0, 1, 4], [3], [7], [2, 5, 6]], [[0, 1, 4], [3, 7], [2, 5, 6]]] := by decide +kernel

def out488 : List Schedule := []

theorem checked488 : fastSearch 1 11 [4, 3, 1, 0, 7, 2, 5, 6] = out488 := by decide +kernel

def out489 : List Schedule := []

theorem checked489 : fastSearch 1 11 [0, 1, 3, 4, 7, 2, 6, 5] = out489 := by decide +kernel

def out490 : List Schedule := []

theorem checked490 : fastSearch 1 11 [3, 1, 0, 4, 7, 2, 6, 5] = out490 := by decide +kernel

def out491 : List Schedule := []

theorem checked491 : fastSearch 1 11 [1, 0, 4, 3, 7, 2, 6, 5] = out491 := by decide +kernel

def out492 : List Schedule := []

theorem checked492 : fastSearch 1 11 [0, 4, 3, 1, 7, 2, 6, 5] = out492 := by decide +kernel

def out493 : List Schedule := []

theorem checked493 : fastSearch 1 11 [4, 3, 1, 0, 7, 2, 6, 5] = out493 := by decide +kernel

theorem next494 : fastNext 1 [0, 1, 3, 4, 2, 7, 5, 6] = [[[0, 1, 3], [4], [2], [7], [5], [6]], [[0], [1], [3, 4], [2, 7], [5], [6]], [[0, 1, 3, 4], [2, 7], [5], [6]], [[0], [1], [3, 4], [2], [7], [5, 6]], [[0, 1, 3, 4], [2], [7], [5, 6]], [[0], [1], [3], [4], [2, 7], [5, 6]], [[0, 1, 3], [4], [2, 7], [5, 6]], [[0, 1], [3, 4], [2, 7], [5, 6]], [[0], [1, 3, 4], [2, 7], [5, 6]], [[0, 1, 3, 4], [2, 7], [5, 6]]] := by decide +kernel

def out495 : List Schedule := []

theorem checked495 : fastSearch 1 12 [3, 1, 0, 4, 2, 7, 5, 6] = out495 := by decide +kernel

def out496 : List Schedule := []

theorem checked496 : fastSearch 1 12 [0, 1, 3, 2, 7, 5, 4, 6] = out496 := by decide +kernel

def out497 : List Schedule := []

theorem checked497 : fastSearch 1 10 [1, 3, 7, 0, 5, 2, 4, 6] = out497 := by decide +kernel

def out498 : List Schedule := []

theorem checked498 : fastSearch 1 10 [1, 3, 7, 0, 2, 5, 6, 4] = out498 := by decide +kernel

def out499 : List Schedule := []

theorem checked499 : fastSearch 1 10 [1, 3, 0, 7, 5, 2, 6, 4] = out499 := by decide +kernel

end MarkedDeterminantCoverage1
