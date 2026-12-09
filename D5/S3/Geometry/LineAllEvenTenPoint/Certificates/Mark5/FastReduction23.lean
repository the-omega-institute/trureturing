/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction23
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction23.next460
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next460 : fastNext 5 [0, 2, 4, 3, 1, 7, 5, 6] = [[[0, 2, 4], [3], [1], [7], [5], [6]], [[0, 2], [4], [3], [1, 7], [5], [6]], [[0], [2, 4], [3], [1, 7], [5], [6]], [[0, 2, 4], [3], [1], [7], [5, 6]]] := by decide +kernel

def out461 : List Schedule := []

theorem checked461 : fastSearch 5 11 [2, 0, 1, 7, 3, 5, 4, 6] = out461 := by decide +kernel

def out462 : List Schedule := []

theorem checked462 : fastSearch 5 11 [0, 2, 7, 3, 1, 5, 4, 6] = out462 := by decide +kernel

def out463 : List Schedule := []

theorem checked463 : fastSearch 5 11 [2, 0, 1, 3, 7, 5, 6, 4] = out463 := by decide +kernel

def out464 : List Schedule := []

theorem checked464 : fastSearch 5 11 [0, 2, 3, 1, 7, 5, 6, 4] = out464 := by decide +kernel

def out465 : List Schedule := []

theorem checked465 : fastSearch 5 11 [0, 2, 1, 7, 3, 5, 6, 4] = out465 := by decide +kernel

def out466 : List Schedule := []

theorem checked466 : fastSearch 5 11 [2, 0, 7, 3, 1, 5, 6, 4] = out466 := by decide +kernel

theorem next467 : fastNext 5 [0, 2, 1, 3, 7, 5, 4, 6] = [[[0, 2], [1, 3], [7], [5], [4], [6]], [[0, 2], [1], [3, 7], [5], [4], [6]], [[0], [2], [1, 3, 7], [5], [4], [6]], [[0, 2], [1], [3], [7], [5], [4, 6]], [[0], [2], [1, 3], [7], [5], [4, 6]], [[0], [2], [1], [3, 7], [5], [4, 6]], [[0, 2], [1, 3, 7], [5], [4, 6]]] := by decide +kernel

def out468 : List Schedule := []

theorem checked468 : fastSearch 5 12 [2, 0, 3, 1, 7, 5, 4, 6] = out468 := by decide +kernel

def out469 : List Schedule := []

theorem checked469 : fastSearch 5 12 [2, 0, 1, 7, 5, 4, 3, 6] = out469 := by decide +kernel

def out470 : List Schedule := []

theorem checked470 : fastSearch 5 12 [0, 2, 7, 5, 4, 3, 1, 6] = out470 := by decide +kernel

def out471 : List Schedule := []

theorem checked471 : fastSearch 5 12 [2, 0, 7, 5, 4, 3, 1, 6] = out471 := by decide +kernel

theorem next472 : fastNext 5 [0, 2, 1, 3, 4, 5, 7, 6] = [[[0, 2], [1, 3], [4], [5], [7], [6]], [[0, 2], [1], [3, 4], [5], [7], [6]], [[0], [2], [1, 3, 4], [5], [7], [6]], [[0, 2], [1, 3, 4, 5], [7], [6]], [[0], [2], [1, 3, 4], [5, 7], [6]], [[0], [2], [1], [3], [4, 5, 7], [6]], [[0, 2], [1, 3], [4, 5, 7], [6]], [[0, 2], [1], [3, 4, 5, 7], [6]], [[0], [2], [1, 3, 4, 5, 7], [6]], [[0, 2], [1, 3, 4, 5, 7], [6]]] := by decide +kernel

def out473 : List Schedule := []

theorem checked473 : fastSearch 5 12 [3, 1, 0, 2, 4, 5, 7, 6] = out473 := by decide +kernel

def out474 : List Schedule := []

theorem checked474 : fastSearch 5 10 [3, 4, 0, 2, 1, 5, 7, 6] = out474 := by decide +kernel

def out475 : List Schedule := []

theorem checked475 : fastSearch 5 10 [3, 0, 4, 1, 7, 5, 2, 6] = out475 := by decide +kernel

def out476 : List Schedule := [[[[3], [4], [0, 7], [5], [2], [1, 6]], [[3, 4, 7], [0, 5], [2], [6], [1]], [[7], [4], [3, 5], [0, 2, 6], [1]], [[7], [4], [5], [3, 6], [2], [0, 1]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

theorem checked476 : fastSearch 5 10 [3, 4, 0, 7, 5, 2, 1, 6] = out476 := by decide +kernel

theorem next477 : fastNext 5 [3, 0, 4, 1, 2, 5, 7, 6] = [[[3], [0, 4], [1, 2], [5], [7], [6]], [[3], [0], [4], [1], [2, 5, 7], [6]], [[3], [0, 4], [1, 2, 5, 7], [6]]] := by decide +kernel

def out478 : List Schedule := []

theorem checked478 : fastSearch 5 10 [3, 0, 1, 7, 4, 5, 2, 6] = out478 := by decide +kernel

def out479 : List Schedule := []

theorem checked479 : fastSearch 5 10 [0, 3, 7, 4, 1, 5, 2, 6] = out479 := by decide +kernel

end MarkedDeterminantCoverage5
