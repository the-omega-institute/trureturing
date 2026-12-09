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
set_option Elab.async false

def out460 : List Schedule := []

def out461 : List Schedule := []

def out462 : List Schedule := []

def out463 : List Schedule := []

def out464 : List Schedule := []

private theorem checkedBatch460 :
    (decide (fastSearch 1 13 [0, 1, 6, 5, 4, 3, 2, 7] = out460) = true) ∧
    (decide (fastSearch 1 13 [1, 0, 6, 5, 4, 3, 2, 7] = out461) = true) ∧
    (decide (fastSearch 1 13 [0, 6, 5, 4, 3, 2, 1, 7] = out462) = true) ∧
    (decide (fastSearch 1 13 [6, 5, 4, 3, 2, 1, 0, 7] = out463) = true) ∧
    (decide (fastSearch 1 12 [3, 1, 0, 2, 4, 5, 7, 6] = out464) = true) := by decide +kernel

theorem checked460 : fastSearch 1 13 [0, 1, 6, 5, 4, 3, 2, 7] = out460 :=
  of_decide_eq_true checkedBatch460.1

theorem checked461 : fastSearch 1 13 [1, 0, 6, 5, 4, 3, 2, 7] = out461 :=
  of_decide_eq_true checkedBatch460.2.1

theorem checked462 : fastSearch 1 13 [0, 6, 5, 4, 3, 2, 1, 7] = out462 :=
  of_decide_eq_true checkedBatch460.2.2.1

theorem checked463 : fastSearch 1 13 [6, 5, 4, 3, 2, 1, 0, 7] = out463 :=
  of_decide_eq_true checkedBatch460.2.2.2.1

theorem checked464 : fastSearch 1 12 [3, 1, 0, 2, 4, 5, 7, 6] = out464 :=
  of_decide_eq_true checkedBatch460.2.2.2.2

def out465 : List Schedule := []

def out466 : List Schedule := []

def out467 : List Schedule := []

def out468 : List Schedule := []

def out469 : List Schedule := []

private theorem checkedBatch465 :
    (decide (fastSearch 1 12 [0, 1, 3, 5, 4, 2, 7, 6] = out465) = true) ∧
    (decide (fastSearch 1 11 [1, 5, 3, 0, 4, 2, 7, 6] = out466) = true) ∧
    (decide (fastSearch 1 10 [1, 3, 5, 0, 7, 4, 2, 6] = out467) = true) ∧
    (decide (fastSearch 1 10 [1, 3, 5, 0, 4, 7, 6, 2] = out468) = true) ∧
    (decide (fastSearch 1 10 [1, 3, 0, 5, 7, 4, 6, 2] = out469) = true) := by decide +kernel

theorem checked465 : fastSearch 1 12 [0, 1, 3, 5, 4, 2, 7, 6] = out465 :=
  of_decide_eq_true checkedBatch465.1

theorem checked466 : fastSearch 1 11 [1, 5, 3, 0, 4, 2, 7, 6] = out466 :=
  of_decide_eq_true checkedBatch465.2.1

theorem checked467 : fastSearch 1 10 [1, 3, 5, 0, 7, 4, 2, 6] = out467 :=
  of_decide_eq_true checkedBatch465.2.2.1

theorem checked468 : fastSearch 1 10 [1, 3, 5, 0, 4, 7, 6, 2] = out468 :=
  of_decide_eq_true checkedBatch465.2.2.2.1

theorem checked469 : fastSearch 1 10 [1, 3, 0, 5, 7, 4, 6, 2] = out469 :=
  of_decide_eq_true checkedBatch465.2.2.2.2

def out470 : List Schedule := []

def out472 : List Schedule := []

def out474 : List Schedule := []

private theorem checkedBatch470 :
    (decide (fastSearch 1 10 [3, 1, 5, 0, 7, 4, 6, 2] = out470) = true) ∧
    (decide (fastNext 1 [1, 3, 0, 5, 4, 7, 2, 6] = [[[1], [3], [0, 5], [4, 7], [2], [6]],
      [[1], [3], [0, 5], [4], [7], [2, 6]],
      [[1], [3], [0], [5], [4, 7], [2, 6]],
      [[1, 3], [0, 5], [4, 7], [2, 6]]]) = true) ∧
    (decide (fastSearch 1 11 [1, 0, 5, 3, 4, 7, 2, 6] = out472) = true) ∧
    (decide (fastNext 1 [1, 0, 3, 5, 4, 2, 7, 6] = [[[1], [0, 3, 5], [4], [2], [7], [6]],
      [[1], [0, 3], [5], [4], [2, 7], [6]],
      [[1], [0], [3, 5], [4], [2, 7], [6]]]) = true) ∧
    (decide (fastSearch 1 12 [0, 3, 1, 5, 4, 2, 7, 6] = out474) = true) := by decide +kernel

theorem checked470 : fastSearch 1 10 [3, 1, 5, 0, 7, 4, 6, 2] = out470 :=
  of_decide_eq_true checkedBatch470.1

theorem next471 : fastNext 1 [1, 3, 0, 5, 4, 7, 2, 6] = [[[1], [3], [0, 5], [4, 7], [2], [6]], [[1], [3], [0, 5], [4], [7], [2, 6]], [[1], [3], [0], [5], [4, 7], [2, 6]], [[1, 3], [0, 5], [4, 7], [2, 6]]] :=
  of_decide_eq_true checkedBatch470.2.1

theorem checked472 : fastSearch 1 11 [1, 0, 5, 3, 4, 7, 2, 6] = out472 :=
  of_decide_eq_true checkedBatch470.2.2.1

theorem next473 : fastNext 1 [1, 0, 3, 5, 4, 2, 7, 6] = [[[1], [0, 3, 5], [4], [2], [7], [6]], [[1], [0, 3], [5], [4], [2, 7], [6]], [[1], [0], [3, 5], [4], [2, 7], [6]]] :=
  of_decide_eq_true checkedBatch470.2.2.2.1

theorem checked474 : fastSearch 1 12 [0, 3, 1, 5, 4, 2, 7, 6] = out474 :=
  of_decide_eq_true checkedBatch470.2.2.2.2

def out475 : List Schedule := []

def out476 : List Schedule := []

def out477 : List Schedule := []

def out478 : List Schedule := []

def out479 : List Schedule := []

private theorem checkedBatch475 :
    (decide (fastSearch 1 12 [3, 1, 0, 5, 4, 2, 7, 6] = out475) = true) ∧
    (decide (fastSearch 1 11 [3, 1, 0, 4, 2, 7, 5, 6] = out476) = true) ∧
    (decide (fastSearch 1 10 [4, 1, 0, 3, 7, 2, 5, 6] = out477) = true) ∧
    (decide (fastSearch 1 10 [0, 1, 4, 7, 3, 5, 2, 6] = out478) = true) ∧
    (decide (fastSearch 1 10 [4, 1, 0, 7, 3, 5, 2, 6] = out479) = true) := by decide +kernel

theorem checked475 : fastSearch 1 12 [3, 1, 0, 5, 4, 2, 7, 6] = out475 :=
  of_decide_eq_true checkedBatch475.1

theorem checked476 : fastSearch 1 11 [3, 1, 0, 4, 2, 7, 5, 6] = out476 :=
  of_decide_eq_true checkedBatch475.2.1

theorem checked477 : fastSearch 1 10 [4, 1, 0, 3, 7, 2, 5, 6] = out477 :=
  of_decide_eq_true checkedBatch475.2.2.1

theorem checked478 : fastSearch 1 10 [0, 1, 4, 7, 3, 5, 2, 6] = out478 :=
  of_decide_eq_true checkedBatch475.2.2.2.1

theorem checked479 : fastSearch 1 10 [4, 1, 0, 7, 3, 5, 2, 6] = out479 :=
  of_decide_eq_true checkedBatch475.2.2.2.2

end MarkedDeterminantCoverage1
