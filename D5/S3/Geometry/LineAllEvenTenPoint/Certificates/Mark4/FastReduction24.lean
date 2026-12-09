/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction24
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction24.checked480
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out480 : List Schedule := []

theorem checked480 : fastSearch 4 9 [6, 2, 1, 7, 4, 0, 5, 3] = out480 := by decide +kernel

theorem next481 : fastNext 4 [1, 2, 6, 0, 4, 7, 3, 5] = [[[1, 2, 6], [0], [4], [7], [3], [5]], [[1, 2, 6], [0, 4], [7], [3], [5]], [[1, 2, 6], [0], [4, 7], [3], [5]], [[1], [2], [6], [0, 4, 7], [3], [5]], [[1, 2, 6], [0, 4, 7], [3], [5]], [[1, 2], [6], [0], [4], [7], [3, 5]], [[1], [2, 6], [0], [4], [7], [3, 5]], [[1, 2], [6], [0, 4, 7], [3, 5]], [[1], [2, 6], [0, 4, 7], [3, 5]], [[1, 2, 6], [0, 4, 7], [3, 5]]] := by decide +kernel

theorem next482 : fastNext 4 [1, 2, 0, 6, 4, 3, 7, 5] = [[[1, 2], [0, 6], [4], [3], [7], [5]], [[1, 2], [0], [6], [4], [3, 7], [5]], [[1], [2], [0, 6], [4], [3, 7], [5]]] := by decide +kernel

def out483 : List Schedule := []

theorem checked483 : fastSearch 4 9 [6, 1, 2, 0, 4, 7, 3, 5] = out483 := by decide +kernel

def out484 : List Schedule := [[[[1], [6], [0, 7], [4], [2], [3, 5]], [[1, 6, 7], [0, 4], [2], [5], [3]], [[7], [6], [1, 4], [0, 2, 5], [3]], [[7], [6], [4], [1, 5], [2], [0, 3]], [[7], [6], [4, 5], [1, 2, 3], [0]]]]

theorem checked484 : fastSearch 4 9 [1, 6, 0, 7, 4, 2, 3, 5] = out484 := by decide +kernel

def out485 : List Schedule := [[[[6], [1, 7], [4], [2], [0], [3, 5]], [[6, 7], [1], [4], [2], [0, 5], [3]], [[7], [6], [1], [4], [2, 5], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

theorem checked485 : fastSearch 4 9 [6, 1, 7, 4, 2, 0, 3, 5] = out485 := by decide +kernel

def out486 : List Schedule := []

theorem checked486 : fastSearch 4 9 [6, 1, 0, 2, 4, 7, 5, 3] = out486 := by decide +kernel

def out487 : List Schedule := []

theorem checked487 : fastSearch 4 9 [6, 1, 4, 2, 0, 7, 5, 3] = out487 := by decide +kernel

def out488 : List Schedule := []

theorem checked488 : fastSearch 4 9 [6, 1, 2, 0, 7, 4, 5, 3] = out488 := by decide +kernel

def out489 : List Schedule := []

theorem checked489 : fastSearch 4 9 [6, 1, 0, 7, 4, 2, 5, 3] = out489 := by decide +kernel

def out490 : List Schedule := [[[[1, 6], [7], [4], [2], [0, 5], [3]], [[6], [1, 7], [4], [2, 5], [0], [3]], [[6], [7], [1, 4, 5], [2], [0], [3]], [[6, 7], [5], [4], [1], [2], [0, 3]], [[7], [6], [5], [4], [1, 2, 3], [0]]], [[[1, 6], [7], [4], [2], [0, 5], [3]], [[6], [1, 7], [4], [2, 5], [0], [3]], [[6, 7], [1], [4], [5], [2], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]], [[[1, 6], [7], [4], [2], [0, 5], [3]], [[6], [1, 7], [4], [2, 5], [0], [3]], [[6, 7], [1, 4, 5], [2], [0, 3]], [[7], [6], [5], [4], [1, 2, 3], [0]]], [[[1, 6], [7], [4], [2], [0, 5], [3]], [[6], [1, 7], [4], [2], [5], [0, 3]], [[6, 7], [1], [4], [2, 5], [3], [0]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]], [[[1], [6, 7], [4], [2], [0, 5], [3]], [[1, 7], [6], [4], [2, 5], [0], [3]], [[7], [1, 6], [4], [5], [2], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]], [[[1], [6, 7], [4], [2], [0, 5], [3]], [[1, 7], [6], [4], [2], [5], [0, 3]], [[7], [1, 6], [4], [2, 5], [3], [0]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

theorem checked490 : fastSearch 4 9 [1, 6, 7, 4, 2, 0, 5, 3] = out490 := by decide +kernel

def out491 : List Schedule := []

theorem checked491 : fastSearch 4 9 [6, 1, 7, 4, 2, 0, 5, 3] = out491 := by decide +kernel

theorem next492 : fastNext 4 [1, 6, 0, 2, 4, 7, 3, 5] = [[[1, 6], [0, 2], [4], [7], [3], [5]], [[1], [6], [0], [2, 4, 7], [3], [5]], [[1, 6], [0, 2, 4, 7], [3], [5]], [[1, 6], [0], [2], [4], [7], [3, 5]], [[1], [6], [0, 2], [4], [7], [3, 5]], [[1, 6], [0, 2, 4], [7], [3, 5]], [[1, 6], [0, 2], [4, 7], [3, 5]], [[1, 6], [0], [2, 4, 7], [3, 5]], [[1], [6], [0, 2, 4, 7], [3, 5]], [[1, 6], [0, 2, 4, 7], [3, 5]]] := by decide +kernel

theorem next493 : fastNext 4 [1, 0, 6, 2, 4, 3, 7, 5] = [[[1], [0, 6], [2], [4], [3, 7], [5]]] := by decide +kernel

def out494 : List Schedule := [[[[1], [0, 2, 6], [4], [7], [5], [3]], [[1], [6], [2], [0, 4, 7], [5], [3]], [[1], [6], [2, 7], [4], [0, 5], [3]], [[1, 6, 7], [2, 4], [5], [0], [3]], [[7], [6], [1], [4], [2, 5], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

theorem checked494 : fastSearch 4 11 [1, 0, 2, 6, 4, 7, 5, 3] = out494 := by decide +kernel

def out495 : List Schedule := [[[[1], [6], [2], [0, 4, 7], [5], [3]], [[1], [6], [2, 7], [4], [0, 5], [3]], [[1, 6, 7], [2, 4], [5], [0], [3]], [[7], [6], [1], [4], [2, 5], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

theorem checked495 : fastSearch 4 11 [1, 6, 2, 0, 4, 7, 5, 3] = out495 := by decide +kernel

theorem next496 : fastNext 4 [1, 0, 2, 6, 4, 3, 5, 7] = [[[1], [0, 2, 6], [4], [3], [5], [7]], [[1], [0, 2], [6], [4], [3, 5], [7]], [[1], [0], [2, 6], [4], [3, 5], [7]], [[1], [0, 2], [6], [4], [3], [5, 7]], [[1], [0], [2, 6], [4], [3], [5, 7]], [[1], [0], [2], [6], [4], [3, 5, 7]], [[1], [0, 2, 6], [4], [3, 5, 7]]] := by decide +kernel

def out497 : List Schedule := []

theorem checked497 : fastSearch 4 12 [1, 6, 4, 3, 2, 0, 5, 7] = out497 := by decide +kernel

def out498 : List Schedule := [[[[2], [1], [3], [0, 4, 6], [7], [5]], [[2], [1, 3, 6], [4], [0], [7], [5]], [[2, 6], [3], [1], [4], [0, 7], [5]], [[6], [2], [3], [1, 4, 7], [0], [5]], [[6], [2], [3, 7], [4], [1], [0, 5]], [[6], [2, 7], [3], [4], [1, 5], [0]], [[6, 7], [2, 3, 4, 5], [1], [0]]]]

theorem checked498 : fastSearch 4 11 [2, 1, 3, 0, 4, 6, 7, 5] = out498 := by decide +kernel

def out499 : List Schedule := [[[[2], [1, 6], [4], [3], [0, 7], [5]], [[2, 6], [1], [4], [3, 7], [0], [5]], [[6], [2], [1, 4, 7], [3], [0], [5]], [[6], [2, 7], [4], [1], [3], [0, 5]], [[6], [7], [2], [4], [1, 3, 5], [0]], [[6], [7], [2, 4, 5], [3], [1], [0]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

theorem checked499 : fastSearch 4 11 [2, 1, 6, 4, 3, 0, 7, 5] = out499 := by decide +kernel

end MarkedDeterminantCoverage4
