/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction23
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction23.checked460
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out460 : List Schedule := []

theorem checked460 : fastSearch 2 11 [1, 0, 2, 4, 7, 5, 6, 3] = out460 := by decide +kernel

def out461 : List Schedule := []

theorem checked461 : fastSearch 2 11 [4, 2, 1, 0, 7, 5, 6, 3] = out461 := by decide +kernel

def out462 : List Schedule := []

theorem checked462 : fastSearch 2 11 [0, 1, 2, 7, 4, 5, 6, 3] = out462 := by decide +kernel

def out463 : List Schedule := []

theorem checked463 : fastSearch 2 11 [2, 1, 0, 7, 4, 5, 6, 3] = out463 := by decide +kernel

def out464 : List Schedule := []

theorem checked464 : fastSearch 2 11 [1, 0, 7, 4, 2, 5, 6, 3] = out464 := by decide +kernel

def out465 : List Schedule := []

theorem checked465 : fastSearch 2 11 [0, 7, 4, 2, 1, 5, 6, 3] = out465 := by decide +kernel

def out466 : List Schedule := []

theorem checked466 : fastSearch 2 11 [7, 4, 2, 1, 0, 5, 6, 3] = out466 := by decide +kernel

theorem next467 : fastNext 2 [0, 1, 2, 4, 7, 5, 3, 6] = [[[0], [1, 2, 4], [7], [5], [3], [6]], [[0, 1], [2], [4, 7], [5], [3], [6]], [[0, 1, 2, 4, 7], [5], [3], [6]], [[0, 1], [2], [4], [7], [5], [3, 6]], [[0, 1, 2, 4], [7], [5], [3, 6]], [[0], [1], [2], [4, 7], [5], [3, 6]], [[0, 1, 2], [4, 7], [5], [3, 6]], [[0, 1], [2, 4, 7], [5], [3, 6]], [[0], [1, 2, 4, 7], [5], [3, 6]], [[0, 1, 2, 4, 7], [5], [3, 6]]] := by decide +kernel

def out468 : List Schedule := []

theorem checked468 : fastSearch 2 11 [0, 2, 7, 4, 1, 5, 3, 6] = out468 := by decide +kernel

def out469 : List Schedule := []

theorem checked469 : fastSearch 2 11 [2, 0, 7, 4, 1, 5, 3, 6] = out469 := by decide +kernel

def out470 : List Schedule := []

theorem checked470 : fastSearch 2 11 [0, 2, 4, 1, 7, 5, 6, 3] = out470 := by decide +kernel

def out471 : List Schedule := []

theorem checked471 : fastSearch 2 11 [0, 2, 1, 7, 4, 5, 6, 3] = out471 := by decide +kernel

theorem next472 : fastNext 2 [0, 2, 1, 4, 7, 5, 3, 6] = [[[0], [2], [1, 4, 7], [5], [3], [6]], [[0, 2], [1, 4, 7], [5], [3], [6]], [[0], [2], [1, 4], [7], [5], [3, 6]], [[0], [2], [1], [4, 7], [5], [3, 6]]] := by decide +kernel

def out473 : List Schedule := []

theorem checked473 : fastSearch 2 12 [2, 1, 0, 4, 7, 5, 3, 6] = out473 := by decide +kernel

def out474 : List Schedule := []

theorem checked474 : fastSearch 2 11 [4, 1, 0, 2, 7, 5, 3, 6] = out474 := by decide +kernel

def out475 : List Schedule := [[[[4], [1], [0, 7], [2], [5], [3, 6]], [[4], [1], [7], [0, 2, 5], [6], [3]], [[4], [1, 7], [5], [2], [0, 6], [3]], [[4], [7], [1, 5], [2], [6], [0, 3]], [[4], [7], [5], [1, 2, 6], [3], [0]], [[4, 7], [5], [6], [2], [1, 3], [0]], [[7], [4, 5, 6], [2, 3], [1], [0]]], [[[4], [1], [0, 7], [2], [5], [3, 6]], [[4], [1, 7], [0, 2, 5, 6], [3]], [[4, 7], [1, 6], [5], [2], [0], [3]], [[7], [4, 6], [1, 5], [2], [0], [3]], [[7], [6], [4, 5], [1], [2], [0, 3]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

theorem checked475 : fastSearch 2 11 [4, 1, 0, 7, 2, 5, 3, 6] = out475 := by decide +kernel

def out476 : List Schedule := []

theorem checked476 : fastSearch 2 11 [1, 0, 4, 2, 7, 5, 6, 3] = out476 := by decide +kernel

def out477 : List Schedule := [[[[0], [4], [1, 2, 7], [5], [6], [3]], [[0, 4], [7], [2], [1, 5], [6], [3]], [[4], [0, 7], [2], [5], [1, 6], [3]], [[4], [7], [0, 2, 5], [6], [1], [3]], [[4, 7], [5], [2], [0, 6], [1], [3]], [[7], [4], [5], [2, 6], [0, 1, 3]], [[7], [4, 5, 6], [2, 3], [1], [0]]]]

theorem checked477 : fastSearch 2 11 [0, 4, 1, 2, 7, 5, 6, 3] = out477 := by decide +kernel

theorem next478 : fastNext 2 [0, 1, 4, 2, 7, 5, 3, 6] = [[[0, 1, 4], [2], [7], [5], [3], [6]], [[0, 1, 4], [2, 7], [5], [3], [6]], [[0, 1], [4], [2], [7], [5], [3, 6]], [[0], [1, 4], [2], [7], [5], [3, 6]]] := by decide +kernel

def out479 : List Schedule := []

theorem checked479 : fastSearch 2 12 [0, 4, 2, 1, 7, 5, 3, 6] = out479 := by decide +kernel

end MarkedDeterminantCoverage2
