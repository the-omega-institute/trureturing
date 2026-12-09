/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction24
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction24.checked480
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out480 : List Schedule := []

theorem checked480 : fastSearch 6 12 [0, 5, 2, 1, 4, 3, 6, 7] = out480 := by decide +kernel

def out481 : List Schedule := []

theorem checked481 : fastSearch 6 12 [2, 1, 0, 5, 4, 6, 3, 7] = out481 := by decide +kernel

def out482 : List Schedule := []

theorem checked482 : fastSearch 6 12 [0, 5, 2, 1, 4, 6, 3, 7] = out482 := by decide +kernel

def out483 : List Schedule := []

theorem checked483 : fastSearch 6 12 [5, 2, 1, 0, 4, 6, 3, 7] = out483 := by decide +kernel

def out484 : List Schedule := []

theorem checked484 : fastSearch 6 11 [5, 0, 2, 4, 1, 3, 7, 6] = out484 := by decide +kernel

def out485 : List Schedule := []

theorem checked485 : fastSearch 6 11 [5, 0, 2, 1, 4, 7, 3, 6] = out485 := by decide +kernel

def out486 : List Schedule := []

theorem checked486 : fastSearch 6 11 [0, 5, 2, 4, 1, 7, 3, 6] = out486 := by decide +kernel

theorem next487 : fastNext 6 [0, 5, 2, 1, 4, 3, 7, 6] = [[[0, 5], [2], [1, 4], [3], [7], [6]], [[0, 5], [2], [1], [4], [3, 7], [6]], [[0], [5], [2], [1, 4], [3, 7], [6]]] := by decide +kernel

def out488 : List Schedule := []

theorem checked488 : fastSearch 6 12 [5, 2, 1, 0, 4, 3, 7, 6] = out488 := by decide +kernel

def out489 : List Schedule := []

theorem checked489 : fastSearch 6 12 [0, 1, 2, 5, 4, 7, 6, 3] = out489 := by decide +kernel

def out490 : List Schedule := []

theorem checked490 : fastSearch 6 12 [2, 1, 0, 5, 4, 7, 6, 3] = out490 := by decide +kernel

def out491 : List Schedule := []

theorem checked491 : fastSearch 6 12 [1, 0, 5, 2, 4, 7, 6, 3] = out491 := by decide +kernel

def out492 : List Schedule := []

theorem checked492 : fastSearch 6 12 [0, 5, 2, 1, 4, 7, 6, 3] = out492 := by decide +kernel

def out493 : List Schedule := []

theorem checked493 : fastSearch 6 12 [5, 2, 1, 0, 4, 7, 6, 3] = out493 := by decide +kernel

theorem next494 : fastNext 6 [0, 1, 2, 5, 4, 3, 6, 7] = [[[0, 1, 2], [5], [4], [3], [6], [7]], [[0, 1], [2, 5], [4], [3], [6], [7]], [[0], [1, 2, 5], [4], [3], [6], [7]], [[0, 1, 2], [5], [4], [3, 6], [7]], [[0], [1, 2, 5], [4], [3, 6], [7]], [[0, 1, 2, 5], [4], [3, 6], [7]], [[0, 1, 2], [5], [4], [3], [6, 7]], [[0], [1, 2, 5], [4], [3], [6, 7]], [[0, 1, 2, 5], [4], [3], [6, 7]], [[0], [1], [2], [5], [4], [3, 6, 7]], [[0, 1, 2], [5], [4], [3, 6, 7]], [[0, 1], [2, 5], [4], [3, 6, 7]], [[0], [1, 2, 5], [4], [3, 6, 7]], [[0, 1, 2, 5], [4], [3, 6, 7]]] := by decide +kernel

def out495 : List Schedule := []

theorem checked495 : fastSearch 6 13 [2, 1, 0, 5, 4, 3, 6, 7] = out495 := by decide +kernel

def out496 : List Schedule := []

theorem checked496 : fastSearch 6 13 [0, 5, 4, 3, 2, 1, 6, 7] = out496 := by decide +kernel

def out497 : List Schedule := []

theorem checked497 : fastSearch 6 13 [5, 4, 3, 2, 1, 0, 6, 7] = out497 := by decide +kernel

def out498 : List Schedule := []

theorem checked498 : fastSearch 6 13 [2, 1, 0, 3, 4, 6, 5, 7] = out498 := by decide +kernel

def out499 : List Schedule := []

theorem checked499 : fastSearch 6 13 [0, 3, 2, 1, 4, 6, 5, 7] = out499 := by decide +kernel

end MarkedDeterminantCoverage6
