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
set_option Elab.async false

def out461 : List Schedule := []

def out462 : List Schedule := []

def out464 : List Schedule := []

private theorem checkedBatch460 :
    (decide (fastNext 7 [1, 4, 0, 2, 6, 3, 5, 7] = [[[1, 4], [0, 2], [6], [3], [5], [7]],
      [[1, 4], [0], [2, 6], [3], [5], [7]],
      [[1], [4], [0, 2, 6], [3], [5], [7]],
      [[1, 4], [0], [2], [6], [3, 5], [7]],
      [[1], [4], [0, 2], [6], [3, 5], [7]],
      [[1], [4], [0], [2, 6], [3, 5], [7]],
      [[1, 4], [0, 2, 6], [3, 5], [7]],
      [[1], [4], [0, 2, 6], [3], [5, 7]],
      [[1, 4], [0, 2], [6], [3, 5, 7]],
      [[1, 4], [0], [2, 6], [3, 5, 7]],
      [[1], [4], [0, 2, 6], [3, 5, 7]],
      [[1, 4], [0, 2, 6], [3, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [1, 0, 4, 6, 3, 2, 5, 7] = out461) = true) ∧
    (decide (fastSearch 7 11 [1, 0, 4, 6, 3, 2, 7, 5] = out462) = true) ∧
    (decide (fastNext 7 [1, 0, 4, 2, 3, 6, 5, 7] = [[[1], [0, 4], [2, 3], [6], [5], [7]],
      [[1], [0, 4], [2], [3, 6], [5], [7]],
      [[1], [0], [4], [2, 3, 6], [5], [7]],
      [[1], [0], [4], [2, 3, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 12 [1, 0, 2, 4, 6, 5, 3, 7] = out464) = true) := by decide +kernel

theorem next460 : fastNext 7 [1, 4, 0, 2, 6, 3, 5, 7] = [[[1, 4], [0, 2], [6], [3], [5], [7]], [[1, 4], [0], [2, 6], [3], [5], [7]], [[1], [4], [0, 2, 6], [3], [5], [7]], [[1, 4], [0], [2], [6], [3, 5], [7]], [[1], [4], [0, 2], [6], [3, 5], [7]], [[1], [4], [0], [2, 6], [3, 5], [7]], [[1, 4], [0, 2, 6], [3, 5], [7]], [[1], [4], [0, 2, 6], [3], [5, 7]], [[1, 4], [0, 2], [6], [3, 5, 7]], [[1, 4], [0], [2, 6], [3, 5, 7]], [[1], [4], [0, 2, 6], [3, 5, 7]], [[1, 4], [0, 2, 6], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch460.1

theorem checked461 : fastSearch 7 11 [1, 0, 4, 6, 3, 2, 5, 7] = out461 :=
  of_decide_eq_true checkedBatch460.2.1

theorem checked462 : fastSearch 7 11 [1, 0, 4, 6, 3, 2, 7, 5] = out462 :=
  of_decide_eq_true checkedBatch460.2.2.1

theorem next463 : fastNext 7 [1, 0, 4, 2, 3, 6, 5, 7] = [[[1], [0, 4], [2, 3], [6], [5], [7]], [[1], [0, 4], [2], [3, 6], [5], [7]], [[1], [0], [4], [2, 3, 6], [5], [7]], [[1], [0], [4], [2, 3, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch460.2.2.2.1

theorem checked464 : fastSearch 7 12 [1, 0, 2, 4, 6, 5, 3, 7] = out464 :=
  of_decide_eq_true checkedBatch460.2.2.2.2

def out465 : List Schedule := []

def out466 : List Schedule := []

def out467 : List Schedule := []

def out468 : List Schedule := []

def out469 : List Schedule := []

private theorem checkedBatch465 :
    (decide (fastSearch 7 12 [1, 4, 2, 0, 6, 5, 3, 7] = out465) = true) ∧
    (decide (fastSearch 7 12 [1, 4, 2, 0, 3, 5, 7, 6] = out466) = true) ∧
    (decide (fastSearch 7 12 [1, 4, 2, 0, 3, 7, 6, 5] = out467) = true) ∧
    (decide (fastSearch 7 12 [1, 2, 0, 4, 7, 6, 5, 3] = out468) = true) ∧
    (decide (fastSearch 7 12 [1, 0, 4, 2, 7, 6, 5, 3] = out469) = true) := by decide +kernel

theorem checked465 : fastSearch 7 12 [1, 4, 2, 0, 6, 5, 3, 7] = out465 :=
  of_decide_eq_true checkedBatch465.1

theorem checked466 : fastSearch 7 12 [1, 4, 2, 0, 3, 5, 7, 6] = out466 :=
  of_decide_eq_true checkedBatch465.2.1

theorem checked467 : fastSearch 7 12 [1, 4, 2, 0, 3, 7, 6, 5] = out467 :=
  of_decide_eq_true checkedBatch465.2.2.1

theorem checked468 : fastSearch 7 12 [1, 2, 0, 4, 7, 6, 5, 3] = out468 :=
  of_decide_eq_true checkedBatch465.2.2.2.1

theorem checked469 : fastSearch 7 12 [1, 0, 4, 2, 7, 6, 5, 3] = out469 :=
  of_decide_eq_true checkedBatch465.2.2.2.2

def out470 : List Schedule := []

def out472 : List Schedule := []

def out473 : List Schedule := []

def out474 : List Schedule := []

private theorem checkedBatch470 :
    (decide (fastSearch 7 12 [1, 4, 2, 0, 7, 6, 5, 3] = out470) = true) ∧
    (decide (fastNext 7 [1, 0, 2, 4, 3, 5, 6, 7] = [[[1], [0, 2, 4], [3], [5], [6], [7]],
      [[1], [0, 2], [4], [3, 5], [6], [7]],
      [[1], [0], [2, 4], [3, 5], [6], [7]],
      [[1], [0, 2], [4], [3], [5, 6], [7]],
      [[1], [0], [2, 4], [3], [5, 6], [7]],
      [[1], [0], [2], [4], [3, 5, 6], [7]],
      [[1], [0, 2, 4], [3, 5, 6], [7]],
      [[1], [0, 2, 4], [3], [5], [6, 7]],
      [[1], [0, 2, 4], [3], [5, 6, 7]],
      [[1], [0, 2], [4], [3, 5, 6, 7]],
      [[1], [0], [2, 4], [3, 5, 6, 7]],
      [[1], [0, 2, 4], [3, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 3, 0, 1, 5, 6, 7] = out472) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 0, 3, 5, 1, 6, 7] = out473) = true) ∧
    (decide (fastSearch 7 10 [2, 4, 3, 0, 5, 1, 6, 7] = out474) = true) := by decide +kernel

theorem checked470 : fastSearch 7 12 [1, 4, 2, 0, 7, 6, 5, 3] = out470 :=
  of_decide_eq_true checkedBatch470.1

theorem next471 : fastNext 7 [1, 0, 2, 4, 3, 5, 6, 7] = [[[1], [0, 2, 4], [3], [5], [6], [7]], [[1], [0, 2], [4], [3, 5], [6], [7]], [[1], [0], [2, 4], [3, 5], [6], [7]], [[1], [0, 2], [4], [3], [5, 6], [7]], [[1], [0], [2, 4], [3], [5, 6], [7]], [[1], [0], [2], [4], [3, 5, 6], [7]], [[1], [0, 2, 4], [3, 5, 6], [7]], [[1], [0, 2, 4], [3], [5], [6, 7]], [[1], [0, 2, 4], [3], [5, 6, 7]], [[1], [0, 2], [4], [3, 5, 6, 7]], [[1], [0], [2, 4], [3, 5, 6, 7]], [[1], [0, 2, 4], [3, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch470.2.1

theorem checked472 : fastSearch 7 10 [4, 2, 3, 0, 1, 5, 6, 7] = out472 :=
  of_decide_eq_true checkedBatch470.2.2.1

theorem checked473 : fastSearch 7 10 [4, 2, 0, 3, 5, 1, 6, 7] = out473 :=
  of_decide_eq_true checkedBatch470.2.2.2.1

theorem checked474 : fastSearch 7 10 [2, 4, 3, 0, 5, 1, 6, 7] = out474 :=
  of_decide_eq_true checkedBatch470.2.2.2.2

def out475 : List Schedule := []

def out476 : List Schedule := []

def out477 : List Schedule := []

def out478 : List Schedule := []

def out479 : List Schedule := []

private theorem checkedBatch475 :
    (decide (fastSearch 7 10 [4, 2, 0, 3, 1, 6, 5, 7] = out475) = true) ∧
    (decide (fastSearch 7 10 [2, 4, 3, 0, 1, 6, 5, 7] = out476) = true) ∧
    (decide (fastSearch 7 10 [2, 4, 0, 3, 6, 5, 1, 7] = out477) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 3, 0, 6, 5, 1, 7] = out478) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 3, 0, 5, 1, 7, 6] = out479) = true) := by decide +kernel

theorem checked475 : fastSearch 7 10 [4, 2, 0, 3, 1, 6, 5, 7] = out475 :=
  of_decide_eq_true checkedBatch475.1

theorem checked476 : fastSearch 7 10 [2, 4, 3, 0, 1, 6, 5, 7] = out476 :=
  of_decide_eq_true checkedBatch475.2.1

theorem checked477 : fastSearch 7 10 [2, 4, 0, 3, 6, 5, 1, 7] = out477 :=
  of_decide_eq_true checkedBatch475.2.2.1

theorem checked478 : fastSearch 7 10 [4, 2, 3, 0, 6, 5, 1, 7] = out478 :=
  of_decide_eq_true checkedBatch475.2.2.2.1

theorem checked479 : fastSearch 7 10 [4, 2, 3, 0, 5, 1, 7, 6] = out479 :=
  of_decide_eq_true checkedBatch475.2.2.2.2

end MarkedDeterminantCoverage7
