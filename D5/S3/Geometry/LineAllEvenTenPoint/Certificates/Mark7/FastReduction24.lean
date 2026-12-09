/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction24
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction24.checked480
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out480 : List Schedule := []

theorem checked480 : fastSearch 7 10 [4, 2, 3, 0, 1, 7, 6, 5] = out480 := by decide +kernel

def out481 : List Schedule := []

theorem checked481 : fastSearch 7 10 [4, 2, 0, 3, 7, 6, 5, 1] = out481 := by decide +kernel

def out482 : List Schedule := []

theorem checked482 : fastSearch 7 10 [2, 4, 3, 0, 7, 6, 5, 1] = out482 := by decide +kernel

def out483 : List Schedule := []

theorem checked483 : fastSearch 7 10 [4, 2, 3, 0, 7, 6, 5, 1] = out483 := by decide +kernel

theorem next484 : fastNext 7 [2, 4, 0, 3, 1, 5, 6, 7] = [[[2, 4], [0, 3], [1], [5], [6], [7]], [[2, 4], [0], [3], [1, 5], [6], [7]], [[2], [4], [0, 3], [1, 5], [6], [7]], [[2, 4], [0], [3], [1], [5, 6], [7]], [[2], [4], [0, 3], [1], [5, 6], [7]], [[2], [4], [0], [3], [1, 5, 6], [7]], [[2, 4], [0, 3], [1, 5, 6], [7]], [[2, 4], [0, 3], [1, 5], [6, 7]], [[2, 4], [0, 3], [1], [5, 6, 7]], [[2, 4], [0], [3], [1, 5, 6, 7]], [[2], [4], [0, 3], [1, 5, 6, 7]], [[2, 4], [0, 3], [1, 5, 6, 7]]] := by decide +kernel

def out485 : List Schedule := []

theorem checked485 : fastSearch 7 10 [4, 2, 1, 0, 5, 3, 6, 7] = out485 := by decide +kernel

def out486 : List Schedule := []

theorem checked486 : fastSearch 7 10 [4, 2, 0, 5, 1, 3, 6, 7] = out486 := by decide +kernel

def out487 : List Schedule := []

theorem checked487 : fastSearch 7 10 [2, 4, 5, 1, 0, 3, 6, 7] = out487 := by decide +kernel

def out488 : List Schedule := []

theorem checked488 : fastSearch 7 10 [4, 2, 0, 1, 5, 6, 3, 7] = out488 := by decide +kernel

def out489 : List Schedule := []

theorem checked489 : fastSearch 7 9 [4, 2, 5, 0, 1, 6, 3, 7] = out489 := by decide +kernel

def out490 : List Schedule := []

theorem checked490 : fastSearch 7 9 [4, 2, 0, 5, 6, 1, 3, 7] = out490 := by decide +kernel

def out491 : List Schedule := []

theorem checked491 : fastSearch 7 8 [5, 4, 2, 0, 6, 1, 3, 7] = out491 := by decide +kernel

def out492 : List Schedule := []

theorem checked492 : fastSearch 7 8 [4, 2, 5, 6, 0, 1, 3, 7] = out492 := by decide +kernel

def out493 : List Schedule := []

theorem checked493 : fastSearch 7 8 [2, 5, 4, 6, 0, 1, 3, 7] = out493 := by decide +kernel

def out494 : List Schedule := []

theorem checked494 : fastSearch 7 8 [4, 2, 5, 0, 6, 3, 1, 7] = out494 := by decide +kernel

def out495 : List Schedule := []

theorem checked495 : fastSearch 7 8 [2, 5, 4, 0, 6, 3, 1, 7] = out495 := by decide +kernel

def out496 : List Schedule := []

theorem checked496 : fastSearch 7 8 [2, 4, 5, 6, 0, 3, 1, 7] = out496 := by decide +kernel

def out497 : List Schedule := []

theorem checked497 : fastSearch 7 8 [5, 4, 2, 6, 0, 3, 1, 7] = out497 := by decide +kernel

def out498 : List Schedule := []

theorem checked498 : fastSearch 7 8 [5, 4, 2, 0, 6, 1, 7, 3] = out498 := by decide +kernel

def out499 : List Schedule := []

theorem checked499 : fastSearch 7 8 [5, 4, 2, 0, 6, 7, 3, 1] = out499 := by decide +kernel

end MarkedDeterminantCoverage7
