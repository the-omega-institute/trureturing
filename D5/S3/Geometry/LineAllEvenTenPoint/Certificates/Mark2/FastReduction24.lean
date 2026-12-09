/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction24
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction24.checked480
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out480 : List Schedule := []

theorem checked480 : fastSearch 2 12 [4, 2, 1, 0, 7, 5, 3, 6] = out480 := by decide +kernel

theorem next481 : fastNext 2 [0, 1, 2, 4, 3, 5, 7, 6] = [[[0], [1, 2, 4], [3], [5], [7], [6]], [[0, 1], [2], [4], [3, 5], [7], [6]], [[0, 1, 2, 4], [3, 5], [7], [6]], [[0, 1], [2], [4], [3], [5, 7], [6]], [[0, 1, 2, 4], [3], [5, 7], [6]], [[0], [1], [2], [4], [3, 5, 7], [6]], [[0], [1, 2], [4], [3, 5, 7], [6]], [[0, 1, 2], [4], [3, 5, 7], [6]], [[0], [1], [2, 4], [3, 5, 7], [6]], [[0], [1, 2, 4], [3, 5, 7], [6]], [[0, 1, 2, 4], [3, 5, 7], [6]]] := by decide +kernel

def out482 : List Schedule := []

theorem checked482 : fastSearch 2 11 [2, 4, 1, 5, 0, 3, 7, 6] = out482 := by decide +kernel

def out483 : List Schedule := []

theorem checked483 : fastSearch 2 11 [2, 4, 1, 0, 5, 7, 3, 6] = out483 := by decide +kernel

def out484 : List Schedule := []

theorem checked484 : fastSearch 2 10 [2, 5, 4, 1, 0, 7, 3, 6] = out484 := by decide +kernel

def out485 : List Schedule := []

theorem checked485 : fastSearch 2 10 [2, 4, 1, 5, 7, 0, 3, 6] = out485 := by decide +kernel

def out486 : List Schedule := []

theorem checked486 : fastSearch 2 10 [2, 1, 5, 4, 7, 0, 3, 6] = out486 := by decide +kernel

def out487 : List Schedule := []

theorem checked487 : fastSearch 2 10 [2, 4, 1, 5, 0, 7, 6, 3] = out487 := by decide +kernel

def out488 : List Schedule := []

theorem checked488 : fastSearch 2 10 [2, 1, 5, 4, 0, 7, 6, 3] = out488 := by decide +kernel

def out489 : List Schedule := []

theorem checked489 : fastSearch 2 10 [2, 1, 4, 5, 7, 0, 6, 3] = out489 := by decide +kernel

def out490 : List Schedule := []

theorem checked490 : fastSearch 2 10 [2, 5, 4, 1, 7, 0, 6, 3] = out490 := by decide +kernel

theorem next491 : fastNext 2 [2, 1, 4, 5, 0, 7, 3, 6] = [[[2], [1, 4, 5], [0], [7], [3], [6]], [[2], [1, 4], [5], [0, 7], [3], [6]], [[2], [1], [4, 5], [0, 7], [3], [6]], [[2], [1, 4], [5], [0], [7], [3, 6]], [[2], [1], [4, 5], [0], [7], [3, 6]], [[2], [1], [4], [5], [0, 7], [3, 6]], [[2], [1, 4, 5], [0, 7], [3, 6]]] := by decide +kernel

theorem next492 : fastNext 2 [2, 1, 4, 0, 5, 3, 7, 6] = [[[2], [1, 4], [0, 5], [3], [7], [6]], [[2], [1, 4], [0], [5], [3, 7], [6]], [[2], [1], [4], [0, 5], [3, 7], [6]]] := by decide +kernel

def out493 : List Schedule := []

theorem checked493 : fastSearch 2 11 [2, 4, 1, 3, 0, 7, 5, 6] = out493 := by decide +kernel

def out494 : List Schedule := []

theorem checked494 : fastSearch 2 11 [2, 4, 1, 0, 7, 3, 5, 6] = out494 := by decide +kernel

def out495 : List Schedule := []

theorem checked495 : fastSearch 2 11 [2, 1, 4, 7, 3, 0, 5, 6] = out495 := by decide +kernel

def out496 : List Schedule := []

theorem checked496 : fastSearch 2 10 [2, 4, 1, 7, 0, 3, 6, 5] = out496 := by decide +kernel

def out497 : List Schedule := []

theorem checked497 : fastSearch 2 10 [2, 1, 4, 7, 0, 6, 3, 5] = out497 := by decide +kernel

theorem next498 : fastNext 2 [2, 1, 4, 0, 7, 3, 6, 5] = [[[2], [1, 4], [0, 7], [3], [6], [5]], [[2], [1, 4], [0], [7], [3, 6], [5]], [[2], [1], [4], [0, 7], [3, 6], [5]]] := by decide +kernel

def out499 : List Schedule := []

theorem checked499 : fastSearch 2 11 [2, 4, 1, 7, 3, 0, 6, 5] = out499 := by decide +kernel

end MarkedDeterminantCoverage2
