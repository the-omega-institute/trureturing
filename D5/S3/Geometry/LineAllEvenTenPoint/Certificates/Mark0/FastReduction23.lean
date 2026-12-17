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
set_option Elab.async false

def out460 : List Schedule := []

def out461 : List Schedule := []

def out462 : List Schedule := []

def out463 : List Schedule := []

def out464 : List Schedule := []

private theorem checkedBatch460 :
    (decide (fastSearch 0 10 [0, 5, 3, 1, 6, 2, 4, 7] = out460) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 5, 6, 2, 1, 4, 7] = out461) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 5, 6, 2, 1, 4, 7] = out462) = true) ∧
    (decide (fastSearch 0 10 [5, 3, 0, 6, 2, 1, 4, 7] = out463) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 3, 1, 2, 6, 7, 4] = out464) = true) := by decide +kernel

theorem checked460 : fastSearch 0 10 [0, 5, 3, 1, 6, 2, 4, 7] = out460 :=
  of_decide_eq_true checkedBatch460.1

theorem checked461 : fastSearch 0 10 [0, 3, 5, 6, 2, 1, 4, 7] = out461 :=
  of_decide_eq_true checkedBatch460.2.1

theorem checked462 : fastSearch 0 10 [3, 0, 5, 6, 2, 1, 4, 7] = out462 :=
  of_decide_eq_true checkedBatch460.2.2.1

theorem checked463 : fastSearch 0 10 [5, 3, 0, 6, 2, 1, 4, 7] = out463 :=
  of_decide_eq_true checkedBatch460.2.2.2.1

theorem checked464 : fastSearch 0 10 [0, 5, 3, 1, 2, 6, 7, 4] = out464 :=
  of_decide_eq_true checkedBatch460.2.2.2.2

def out465 : List Schedule := []

def out466 : List Schedule := []

def out467 : List Schedule := []

def out468 : List Schedule := []

def out469 : List Schedule := []

private theorem checkedBatch465 :
    (decide (fastSearch 0 10 [5, 3, 0, 2, 1, 6, 7, 4] = out465) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 3, 6, 1, 2, 7, 4] = out466) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 3, 1, 6, 7, 2, 4] = out467) = true) ∧
    (decide (fastSearch 0 8 [0, 6, 5, 3, 1, 7, 2, 4] = out468) = true) ∧
    (decide (fastSearch 0 8 [0, 5, 3, 6, 7, 1, 2, 4] = out469) = true) := by decide +kernel

theorem checked465 : fastSearch 0 10 [5, 3, 0, 2, 1, 6, 7, 4] = out465 :=
  of_decide_eq_true checkedBatch465.1

theorem checked466 : fastSearch 0 9 [0, 5, 3, 6, 1, 2, 7, 4] = out466 :=
  of_decide_eq_true checkedBatch465.2.1

theorem checked467 : fastSearch 0 9 [0, 5, 3, 1, 6, 7, 2, 4] = out467 :=
  of_decide_eq_true checkedBatch465.2.2.1

theorem checked468 : fastSearch 0 8 [0, 6, 5, 3, 1, 7, 2, 4] = out468 :=
  of_decide_eq_true checkedBatch465.2.2.2.1

theorem checked469 : fastSearch 0 8 [0, 5, 3, 6, 7, 1, 2, 4] = out469 :=
  of_decide_eq_true checkedBatch465.2.2.2.2

def out470 : List Schedule := []

def out471 : List Schedule := []

def out472 : List Schedule := []

def out473 : List Schedule := []

def out474 : List Schedule := []

private theorem checkedBatch470 :
    (decide (fastSearch 0 8 [0, 3, 6, 5, 7, 1, 2, 4] = out470) = true) ∧
    (decide (fastSearch 0 8 [6, 5, 3, 0, 7, 1, 2, 4] = out471) = true) ∧
    (decide (fastSearch 0 8 [0, 5, 3, 6, 1, 7, 4, 2] = out472) = true) ∧
    (decide (fastSearch 0 8 [0, 3, 6, 5, 1, 7, 4, 2] = out473) = true) ∧
    (decide (fastSearch 0 8 [6, 5, 3, 0, 1, 7, 4, 2] = out474) = true) := by decide +kernel

theorem checked470 : fastSearch 0 8 [0, 3, 6, 5, 7, 1, 2, 4] = out470 :=
  of_decide_eq_true checkedBatch470.1

theorem checked471 : fastSearch 0 8 [6, 5, 3, 0, 7, 1, 2, 4] = out471 :=
  of_decide_eq_true checkedBatch470.2.1

theorem checked472 : fastSearch 0 8 [0, 5, 3, 6, 1, 7, 4, 2] = out472 :=
  of_decide_eq_true checkedBatch470.2.2.1

theorem checked473 : fastSearch 0 8 [0, 3, 6, 5, 1, 7, 4, 2] = out473 :=
  of_decide_eq_true checkedBatch470.2.2.2.1

theorem checked474 : fastSearch 0 8 [6, 5, 3, 0, 1, 7, 4, 2] = out474 :=
  of_decide_eq_true checkedBatch470.2.2.2.2

def out475 : List Schedule := []

def out476 : List Schedule := []

def out477 : List Schedule := []

def out478 : List Schedule := []

def out479 : List Schedule := []

private theorem checkedBatch475 :
    (decide (fastSearch 0 8 [0, 3, 5, 6, 7, 1, 4, 2] = out475) = true) ∧
    (decide (fastSearch 0 8 [5, 3, 0, 6, 7, 1, 4, 2] = out476) = true) ∧
    (decide (fastSearch 0 8 [3, 0, 6, 5, 7, 1, 4, 2] = out477) = true) ∧
    (decide (fastSearch 0 8 [0, 6, 5, 3, 7, 1, 4, 2] = out478) = true) ∧
    (decide (fastSearch 0 8 [6, 5, 3, 0, 7, 1, 4, 2] = out479) = true) := by decide +kernel

theorem checked475 : fastSearch 0 8 [0, 3, 5, 6, 7, 1, 4, 2] = out475 :=
  of_decide_eq_true checkedBatch475.1

theorem checked476 : fastSearch 0 8 [5, 3, 0, 6, 7, 1, 4, 2] = out476 :=
  of_decide_eq_true checkedBatch475.2.1

theorem checked477 : fastSearch 0 8 [3, 0, 6, 5, 7, 1, 4, 2] = out477 :=
  of_decide_eq_true checkedBatch475.2.2.1

theorem checked478 : fastSearch 0 8 [0, 6, 5, 3, 7, 1, 4, 2] = out478 :=
  of_decide_eq_true checkedBatch475.2.2.2.1

theorem checked479 : fastSearch 0 8 [6, 5, 3, 0, 7, 1, 4, 2] = out479 :=
  of_decide_eq_true checkedBatch475.2.2.2.2

end MarkedDeterminantCoverage0
