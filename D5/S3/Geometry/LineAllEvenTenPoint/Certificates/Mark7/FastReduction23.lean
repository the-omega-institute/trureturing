/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction23
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction23.next460
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next460 : fastNext 7 [1, 4, 0, 2, 6, 3, 5, 7] = [[[1, 4], [0, 2], [6], [3], [5], [7]], [[1, 4], [0], [2, 6], [3], [5], [7]], [[1], [4], [0, 2, 6], [3], [5], [7]], [[1, 4], [0], [2], [6], [3, 5], [7]], [[1], [4], [0, 2], [6], [3, 5], [7]], [[1], [4], [0], [2, 6], [3, 5], [7]], [[1, 4], [0, 2, 6], [3, 5], [7]], [[1], [4], [0, 2, 6], [3], [5, 7]], [[1, 4], [0, 2], [6], [3, 5, 7]], [[1, 4], [0], [2, 6], [3, 5, 7]], [[1], [4], [0, 2, 6], [3, 5, 7]], [[1, 4], [0, 2, 6], [3, 5, 7]]] := by decide +kernel

def out461 : List Schedule := []

theorem checked461 : fastSearch 7 11 [1, 0, 4, 6, 3, 2, 5, 7] = out461 := by decide +kernel

def out462 : List Schedule := []

theorem checked462 : fastSearch 7 11 [1, 0, 4, 6, 3, 2, 7, 5] = out462 := by decide +kernel

theorem next463 : fastNext 7 [1, 0, 4, 2, 3, 6, 5, 7] = [[[1], [0, 4], [2, 3], [6], [5], [7]], [[1], [0, 4], [2], [3, 6], [5], [7]], [[1], [0], [4], [2, 3, 6], [5], [7]], [[1], [0], [4], [2, 3, 6], [5, 7]]] := by decide +kernel

def out464 : List Schedule := []

theorem checked464 : fastSearch 7 12 [1, 0, 2, 4, 6, 5, 3, 7] = out464 := by decide +kernel

def out465 : List Schedule := []

theorem checked465 : fastSearch 7 12 [1, 4, 2, 0, 6, 5, 3, 7] = out465 := by decide +kernel

def out466 : List Schedule := []

theorem checked466 : fastSearch 7 12 [1, 4, 2, 0, 3, 5, 7, 6] = out466 := by decide +kernel

def out467 : List Schedule := []

theorem checked467 : fastSearch 7 12 [1, 4, 2, 0, 3, 7, 6, 5] = out467 := by decide +kernel

def out468 : List Schedule := []

theorem checked468 : fastSearch 7 12 [1, 2, 0, 4, 7, 6, 5, 3] = out468 := by decide +kernel

def out469 : List Schedule := []

theorem checked469 : fastSearch 7 12 [1, 0, 4, 2, 7, 6, 5, 3] = out469 := by decide +kernel

def out470 : List Schedule := []

theorem checked470 : fastSearch 7 12 [1, 4, 2, 0, 7, 6, 5, 3] = out470 := by decide +kernel

theorem next471 : fastNext 7 [1, 0, 2, 4, 3, 5, 6, 7] = [[[1], [0, 2, 4], [3], [5], [6], [7]], [[1], [0, 2], [4], [3, 5], [6], [7]], [[1], [0], [2, 4], [3, 5], [6], [7]], [[1], [0, 2], [4], [3], [5, 6], [7]], [[1], [0], [2, 4], [3], [5, 6], [7]], [[1], [0], [2], [4], [3, 5, 6], [7]], [[1], [0, 2, 4], [3, 5, 6], [7]], [[1], [0, 2, 4], [3], [5], [6, 7]], [[1], [0, 2, 4], [3], [5, 6, 7]], [[1], [0, 2], [4], [3, 5, 6, 7]], [[1], [0], [2, 4], [3, 5, 6, 7]], [[1], [0, 2, 4], [3, 5, 6, 7]]] := by decide +kernel

def out472 : List Schedule := []

theorem checked472 : fastSearch 7 10 [4, 2, 3, 0, 1, 5, 6, 7] = out472 := by decide +kernel

def out473 : List Schedule := []

theorem checked473 : fastSearch 7 10 [4, 2, 0, 3, 5, 1, 6, 7] = out473 := by decide +kernel

def out474 : List Schedule := []

theorem checked474 : fastSearch 7 10 [2, 4, 3, 0, 5, 1, 6, 7] = out474 := by decide +kernel

def out475 : List Schedule := []

theorem checked475 : fastSearch 7 10 [4, 2, 0, 3, 1, 6, 5, 7] = out475 := by decide +kernel

def out476 : List Schedule := []

theorem checked476 : fastSearch 7 10 [2, 4, 3, 0, 1, 6, 5, 7] = out476 := by decide +kernel

def out477 : List Schedule := []

theorem checked477 : fastSearch 7 10 [2, 4, 0, 3, 6, 5, 1, 7] = out477 := by decide +kernel

def out478 : List Schedule := []

theorem checked478 : fastSearch 7 10 [4, 2, 3, 0, 6, 5, 1, 7] = out478 := by decide +kernel

def out479 : List Schedule := []

theorem checked479 : fastSearch 7 10 [4, 2, 3, 0, 5, 1, 7, 6] = out479 := by decide +kernel

end MarkedDeterminantCoverage7
