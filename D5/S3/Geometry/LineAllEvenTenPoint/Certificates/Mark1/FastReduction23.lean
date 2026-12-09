/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction23
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction23.checked460
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out460 : List Schedule := []

theorem checked460 : fastSearch 1 13 [0, 1, 6, 5, 4, 3, 2, 7] = out460 := by decide +kernel

def out461 : List Schedule := []

theorem checked461 : fastSearch 1 13 [1, 0, 6, 5, 4, 3, 2, 7] = out461 := by decide +kernel

def out462 : List Schedule := []

theorem checked462 : fastSearch 1 13 [0, 6, 5, 4, 3, 2, 1, 7] = out462 := by decide +kernel

def out463 : List Schedule := []

theorem checked463 : fastSearch 1 13 [6, 5, 4, 3, 2, 1, 0, 7] = out463 := by decide +kernel

def out464 : List Schedule := []

theorem checked464 : fastSearch 1 12 [3, 1, 0, 2, 4, 5, 7, 6] = out464 := by decide +kernel

def out465 : List Schedule := []

theorem checked465 : fastSearch 1 12 [0, 1, 3, 5, 4, 2, 7, 6] = out465 := by decide +kernel

def out466 : List Schedule := []

theorem checked466 : fastSearch 1 11 [1, 5, 3, 0, 4, 2, 7, 6] = out466 := by decide +kernel

def out467 : List Schedule := []

theorem checked467 : fastSearch 1 10 [1, 3, 5, 0, 7, 4, 2, 6] = out467 := by decide +kernel

def out468 : List Schedule := []

theorem checked468 : fastSearch 1 10 [1, 3, 5, 0, 4, 7, 6, 2] = out468 := by decide +kernel

def out469 : List Schedule := []

theorem checked469 : fastSearch 1 10 [1, 3, 0, 5, 7, 4, 6, 2] = out469 := by decide +kernel

def out470 : List Schedule := []

theorem checked470 : fastSearch 1 10 [3, 1, 5, 0, 7, 4, 6, 2] = out470 := by decide +kernel

theorem next471 : fastNext 1 [1, 3, 0, 5, 4, 7, 2, 6] = [[[1], [3], [0, 5], [4, 7], [2], [6]], [[1], [3], [0, 5], [4], [7], [2, 6]], [[1], [3], [0], [5], [4, 7], [2, 6]], [[1, 3], [0, 5], [4, 7], [2, 6]]] := by decide +kernel

def out472 : List Schedule := []

theorem checked472 : fastSearch 1 11 [1, 0, 5, 3, 4, 7, 2, 6] = out472 := by decide +kernel

theorem next473 : fastNext 1 [1, 0, 3, 5, 4, 2, 7, 6] = [[[1], [0, 3, 5], [4], [2], [7], [6]], [[1], [0, 3], [5], [4], [2, 7], [6]], [[1], [0], [3, 5], [4], [2, 7], [6]]] := by decide +kernel

def out474 : List Schedule := []

theorem checked474 : fastSearch 1 12 [0, 3, 1, 5, 4, 2, 7, 6] = out474 := by decide +kernel

def out475 : List Schedule := []

theorem checked475 : fastSearch 1 12 [3, 1, 0, 5, 4, 2, 7, 6] = out475 := by decide +kernel

def out476 : List Schedule := []

theorem checked476 : fastSearch 1 11 [3, 1, 0, 4, 2, 7, 5, 6] = out476 := by decide +kernel

def out477 : List Schedule := []

theorem checked477 : fastSearch 1 10 [4, 1, 0, 3, 7, 2, 5, 6] = out477 := by decide +kernel

def out478 : List Schedule := []

theorem checked478 : fastSearch 1 10 [0, 1, 4, 7, 3, 5, 2, 6] = out478 := by decide +kernel

def out479 : List Schedule := []

theorem checked479 : fastSearch 1 10 [4, 1, 0, 7, 3, 5, 2, 6] = out479 := by decide +kernel

end MarkedDeterminantCoverage1
