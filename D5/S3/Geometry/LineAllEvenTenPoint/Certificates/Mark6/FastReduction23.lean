/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction23
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction23.checked460
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out460 : List Schedule := []

theorem checked460 : fastSearch 6 11 [3, 0, 1, 5, 7, 6, 4, 2] = out460 := by decide +kernel

def out461 : List Schedule := []

theorem checked461 : fastSearch 6 11 [0, 3, 5, 1, 7, 6, 4, 2] = out461 := by decide +kernel

def out462 : List Schedule := []

theorem checked462 : fastSearch 6 11 [3, 0, 5, 1, 7, 6, 4, 2] = out462 := by decide +kernel

theorem next463 : fastNext 6 [0, 3, 1, 5, 2, 4, 6, 7] = [[[0, 3], [1, 5], [2], [4], [6], [7]], [[0, 3], [1], [5], [2, 4], [6], [7]], [[0], [3], [1, 5], [2, 4], [6], [7]], [[0, 3], [1, 5], [2, 4, 6], [7]], [[0, 3], [1, 5], [2, 4], [6, 7]], [[0], [3], [1], [5], [2], [4, 6, 7]], [[0, 3], [1, 5], [2], [4, 6, 7]], [[0, 3], [1], [5], [2, 4, 6, 7]], [[0], [3], [1, 5], [2, 4, 6, 7]], [[0, 3], [1, 5], [2, 4, 6, 7]]] := by decide +kernel

def out464 : List Schedule := []

theorem checked464 : fastSearch 6 12 [3, 1, 0, 2, 5, 6, 4, 7] = out464 := by decide +kernel

def out465 : List Schedule := []

theorem checked465 : fastSearch 6 11 [3, 1, 5, 2, 0, 4, 7, 6] = out465 := by decide +kernel

def out466 : List Schedule := []

theorem checked466 : fastSearch 6 11 [3, 1, 0, 5, 2, 7, 4, 6] = out466 := by decide +kernel

theorem next467 : fastNext 6 [3, 1, 0, 2, 5, 4, 7, 6] = [[[3], [1], [0, 2, 5], [4], [7], [6]], [[3], [1], [0, 2], [5], [4, 7], [6]], [[3], [1], [0], [2, 5], [4, 7], [6]]] := by decide +kernel

def out468 : List Schedule := []

theorem checked468 : fastSearch 6 11 [3, 1, 0, 2, 5, 7, 6, 4] = out468 := by decide +kernel

def out469 : List Schedule := []

theorem checked469 : fastSearch 6 11 [1, 0, 3, 2, 7, 5, 6, 4] = out469 := by decide +kernel

def out470 : List Schedule := []

theorem checked470 : fastSearch 6 11 [0, 3, 1, 2, 7, 5, 6, 4] = out470 := by decide +kernel

def out471 : List Schedule := []

theorem checked471 : fastSearch 6 11 [0, 1, 3, 7, 5, 2, 6, 4] = out471 := by decide +kernel

def out472 : List Schedule := []

theorem checked472 : fastSearch 6 11 [3, 1, 0, 7, 5, 2, 6, 4] = out472 := by decide +kernel

theorem next473 : fastNext 6 [0, 1, 3, 2, 5, 7, 6, 4] = [[[0, 1, 3], [2], [5], [7], [6], [4]], [[0, 1], [3], [2, 5], [7], [6], [4]], [[0], [1, 3], [2, 5], [7], [6], [4]], [[0, 1], [3], [2], [5, 7], [6], [4]], [[0], [1, 3], [2], [5, 7], [6], [4]], [[0], [1], [3], [2, 5, 7], [6], [4]], [[0, 1, 3], [2, 5, 7], [6], [4]]] := by decide +kernel

def out474 : List Schedule := []

theorem checked474 : fastSearch 6 12 [3, 1, 0, 2, 5, 7, 6, 4] = out474 := by decide +kernel

def out475 : List Schedule := []

theorem checked475 : fastSearch 6 12 [1, 0, 3, 5, 2, 7, 6, 4] = out475 := by decide +kernel

def out476 : List Schedule := []

theorem checked476 : fastSearch 6 12 [0, 3, 1, 5, 2, 7, 6, 4] = out476 := by decide +kernel

def out477 : List Schedule := []

theorem checked477 : fastSearch 6 12 [3, 1, 0, 5, 2, 7, 6, 4] = out477 := by decide +kernel

theorem next478 : fastNext 6 [0, 1, 3, 2, 5, 4, 6, 7] = [[[0, 1, 3], [2], [5], [4], [6], [7]], [[0, 1], [3], [2, 5], [4], [6], [7]], [[0], [1, 3], [2, 5], [4], [6], [7]], [[0, 1, 3], [2], [5], [4, 6], [7]], [[0, 1, 3], [2], [5], [4], [6, 7]], [[0], [1], [3], [2], [5], [4, 6, 7]], [[0, 1, 3], [2], [5], [4, 6, 7]], [[0, 1], [3], [2, 5], [4, 6, 7]], [[0], [1, 3], [2, 5], [4, 6, 7]], [[0, 1, 3], [2, 5], [4, 6, 7]]] := by decide +kernel

def out479 : List Schedule := []

theorem checked479 : fastSearch 6 12 [1, 0, 5, 2, 4, 3, 6, 7] = out479 := by decide +kernel

end MarkedDeterminantCoverage6
