/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction23
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction23.checked460
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out460 : List Schedule := [[[[1, 6], [2], [0], [4], [3, 5], [7]], [[6], [1], [2], [0, 4, 5], [3], [7]], [[6], [1], [2, 5], [4], [0], [3, 7]], [[6], [1, 5], [2], [4], [0, 7], [3]], [[6], [5], [1, 2, 4, 7], [0, 3]], [[6], [5, 7], [4], [2], [1, 3], [0]], [[6, 7], [5], [4], [2, 3], [1], [0]]], [[[1], [6], [2], [0], [4], [3, 5, 7]], [[1], [6], [2], [0, 4, 7], [5], [3]], [[1], [6], [2, 7], [4], [0, 5], [3]], [[1, 6, 7], [2, 4], [5], [0], [3]], [[7], [6], [1], [4], [2, 5], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]], [[[1], [6], [2], [0, 4], [3, 5, 7]], [[1, 6], [2], [4], [0, 7], [5], [3]], [[6], [1, 2], [4], [7], [0, 5], [3]], [[6], [2], [1, 4, 7], [5], [0], [3]], [[6], [2], [7], [4], [1, 5], [0, 3]], [[6], [2, 7], [4], [5], [1, 3], [0]], [[6], [7], [2, 4, 5], [3], [1], [0]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

theorem checked460 : fastSearch 4 11 [1, 6, 2, 0, 4, 3, 5, 7] = out460 := by decide +kernel

def out461 : List Schedule := []

theorem checked461 : fastSearch 4 10 [2, 1, 6, 0, 4, 5, 3, 7] = out461 := by decide +kernel

def out462 : List Schedule := []

theorem checked462 : fastSearch 4 10 [2, 1, 0, 6, 4, 5, 7, 3] = out462 := by decide +kernel

def out463 : List Schedule := [[[[1, 2, 6], [0, 4], [5], [7], [3]], [[6], [2], [1], [4], [0, 5, 7], [3]], [[6], [2], [1, 4, 7], [5], [0], [3]], [[6], [2], [7], [4], [1, 5], [0, 3]], [[6], [2, 7], [4], [5], [1, 3], [0]], [[6], [7], [2, 4, 5], [3], [1], [0]], [[6, 7], [5], [4], [2, 3], [1], [0]]], [[[1], [2, 6], [0], [4], [5, 7], [3]], [[1], [6], [2], [0, 4, 7], [5], [3]], [[1], [6], [2, 7], [4], [0, 5], [3]], [[1, 6, 7], [2, 4], [5], [0], [3]], [[7], [6], [1], [4], [2, 5], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

theorem checked463 : fastSearch 4 10 [1, 2, 6, 0, 4, 5, 7, 3] = out463 := by decide +kernel

def out464 : List Schedule := []

theorem checked464 : fastSearch 4 10 [2, 1, 6, 0, 5, 4, 7, 3] = out464 := by decide +kernel

theorem next465 : fastNext 4 [1, 2, 0, 6, 4, 5, 3, 7] = [[[1, 2], [0, 6], [4], [5], [3], [7]], [[1, 2], [0], [6], [4], [5], [3, 7]], [[1], [2], [0, 6], [4], [5], [3, 7]], [[1, 2], [0, 6], [4, 5], [3, 7]]] := by decide +kernel

def out466 : List Schedule := [[[[1], [6], [0, 2], [4], [5, 7], [3]], [[1], [6], [2], [0, 4, 7], [5], [3]], [[1], [6], [2, 7], [4], [0, 5], [3]], [[1, 6, 7], [2, 4], [5], [0], [3]], [[7], [6], [1], [4], [2, 5], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

theorem checked466 : fastSearch 4 10 [1, 6, 0, 2, 4, 5, 7, 3] = out466 := by decide +kernel

def out467 : List Schedule := []

theorem checked467 : fastSearch 4 10 [1, 6, 0, 5, 4, 2, 7, 3] = out467 := by decide +kernel

theorem next468 : fastNext 4 [1, 0, 6, 2, 4, 5, 3, 7] = [[[1], [0], [6], [2, 4, 5], [3], [7]], [[1], [0, 6], [2], [4], [5], [3, 7]], [[1], [0, 6], [2, 4, 5], [3, 7]]] := by decide +kernel

def out469 : List Schedule := []

theorem checked469 : fastSearch 4 10 [2, 1, 6, 0, 4, 3, 7, 5] = out469 := by decide +kernel

def out470 : List Schedule := []

theorem checked470 : fastSearch 4 10 [2, 1, 0, 6, 4, 7, 3, 5] = out470 := by decide +kernel

def out471 : List Schedule := []

theorem checked471 : fastSearch 4 9 [6, 2, 1, 0, 4, 7, 3, 5] = out471 := by decide +kernel

def out472 : List Schedule := []

theorem checked472 : fastSearch 4 9 [6, 2, 1, 4, 0, 7, 3, 5] = out472 := by decide +kernel

def out473 : List Schedule := []

theorem checked473 : fastSearch 4 9 [6, 2, 1, 0, 7, 4, 3, 5] = out473 := by decide +kernel

def out474 : List Schedule := [[[[1], [2, 6], [7], [4], [0], [3, 5]], [[1], [6], [2, 7], [4], [0, 5], [3]], [[1, 6, 7], [2, 4], [5], [0], [3]], [[7], [6], [1], [4], [2, 5], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

theorem checked474 : fastSearch 4 9 [1, 2, 6, 7, 4, 0, 3, 5] = out474 := by decide +kernel

def out475 : List Schedule := []

theorem checked475 : fastSearch 4 9 [6, 2, 1, 7, 4, 0, 3, 5] = out475 := by decide +kernel

def out476 : List Schedule := []

theorem checked476 : fastSearch 4 9 [2, 1, 6, 0, 4, 7, 5, 3] = out476 := by decide +kernel

def out477 : List Schedule := [[[[1], [6], [2], [0, 4, 7], [5], [3]], [[1], [6], [2, 7], [4], [0, 5], [3]], [[1, 6, 7], [2, 4], [5], [0], [3]], [[7], [6], [1], [4], [2, 5], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

theorem checked477 : fastSearch 4 9 [1, 6, 2, 0, 4, 7, 5, 3] = out477 := by decide +kernel

def out478 : List Schedule := []

theorem checked478 : fastSearch 4 9 [2, 1, 6, 7, 4, 0, 5, 3] = out478 := by decide +kernel

def out479 : List Schedule := [[[[1], [6], [2, 7], [4], [0, 5], [3]], [[1, 6, 7], [2, 4], [5], [0], [3]], [[7], [6], [1], [4], [2, 5], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

theorem checked479 : fastSearch 4 9 [1, 6, 2, 7, 4, 0, 5, 3] = out479 := by decide +kernel

end MarkedDeterminantCoverage4
