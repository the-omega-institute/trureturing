/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction23
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction23.checked460
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out460 : List Schedule := []

theorem checked460 : fastSearch 0 10 [0, 5, 3, 1, 6, 2, 4, 7] = out460 := by decide +kernel

def out461 : List Schedule := []

theorem checked461 : fastSearch 0 10 [0, 3, 5, 6, 2, 1, 4, 7] = out461 := by decide +kernel

def out462 : List Schedule := []

theorem checked462 : fastSearch 0 10 [3, 0, 5, 6, 2, 1, 4, 7] = out462 := by decide +kernel

def out463 : List Schedule := []

theorem checked463 : fastSearch 0 10 [5, 3, 0, 6, 2, 1, 4, 7] = out463 := by decide +kernel

def out464 : List Schedule := []

theorem checked464 : fastSearch 0 10 [0, 5, 3, 1, 2, 6, 7, 4] = out464 := by decide +kernel

def out465 : List Schedule := []

theorem checked465 : fastSearch 0 10 [5, 3, 0, 2, 1, 6, 7, 4] = out465 := by decide +kernel

def out466 : List Schedule := []

theorem checked466 : fastSearch 0 9 [0, 5, 3, 6, 1, 2, 7, 4] = out466 := by decide +kernel

def out467 : List Schedule := []

theorem checked467 : fastSearch 0 9 [0, 5, 3, 1, 6, 7, 2, 4] = out467 := by decide +kernel

def out468 : List Schedule := []

theorem checked468 : fastSearch 0 8 [0, 6, 5, 3, 1, 7, 2, 4] = out468 := by decide +kernel

def out469 : List Schedule := []

theorem checked469 : fastSearch 0 8 [0, 5, 3, 6, 7, 1, 2, 4] = out469 := by decide +kernel

def out470 : List Schedule := []

theorem checked470 : fastSearch 0 8 [0, 3, 6, 5, 7, 1, 2, 4] = out470 := by decide +kernel

def out471 : List Schedule := []

theorem checked471 : fastSearch 0 8 [6, 5, 3, 0, 7, 1, 2, 4] = out471 := by decide +kernel

def out472 : List Schedule := []

theorem checked472 : fastSearch 0 8 [0, 5, 3, 6, 1, 7, 4, 2] = out472 := by decide +kernel

def out473 : List Schedule := []

theorem checked473 : fastSearch 0 8 [0, 3, 6, 5, 1, 7, 4, 2] = out473 := by decide +kernel

def out474 : List Schedule := []

theorem checked474 : fastSearch 0 8 [6, 5, 3, 0, 1, 7, 4, 2] = out474 := by decide +kernel

def out475 : List Schedule := []

theorem checked475 : fastSearch 0 8 [0, 3, 5, 6, 7, 1, 4, 2] = out475 := by decide +kernel

def out476 : List Schedule := []

theorem checked476 : fastSearch 0 8 [5, 3, 0, 6, 7, 1, 4, 2] = out476 := by decide +kernel

def out477 : List Schedule := []

theorem checked477 : fastSearch 0 8 [3, 0, 6, 5, 7, 1, 4, 2] = out477 := by decide +kernel

def out478 : List Schedule := []

theorem checked478 : fastSearch 0 8 [0, 6, 5, 3, 7, 1, 4, 2] = out478 := by decide +kernel

def out479 : List Schedule := []

theorem checked479 : fastSearch 0 8 [6, 5, 3, 0, 7, 1, 4, 2] = out479 := by decide +kernel

end MarkedDeterminantCoverage0
