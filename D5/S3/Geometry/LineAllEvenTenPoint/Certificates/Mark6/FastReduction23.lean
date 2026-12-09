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
set_option Elab.async false

def out460 : List Schedule := []

def out461 : List Schedule := []

def out462 : List Schedule := []

def out464 : List Schedule := []

private theorem checkedBatch460 :
    (decide (fastSearch 6 11 [3, 0, 1, 5, 7, 6, 4, 2] = out460) = true) ∧
    (decide (fastSearch 6 11 [0, 3, 5, 1, 7, 6, 4, 2] = out461) = true) ∧
    (decide (fastSearch 6 11 [3, 0, 5, 1, 7, 6, 4, 2] = out462) = true) ∧
    (decide (fastNext 6 [0, 3, 1, 5, 2, 4, 6, 7] = [[[0, 3], [1, 5], [2], [4], [6], [7]],
      [[0, 3], [1], [5], [2, 4], [6], [7]],
      [[0], [3], [1, 5], [2, 4], [6], [7]],
      [[0, 3], [1, 5], [2, 4, 6], [7]],
      [[0, 3], [1, 5], [2, 4], [6, 7]],
      [[0], [3], [1], [5], [2], [4, 6, 7]],
      [[0, 3], [1, 5], [2], [4, 6, 7]],
      [[0, 3], [1], [5], [2, 4, 6, 7]],
      [[0], [3], [1, 5], [2, 4, 6, 7]],
      [[0, 3], [1, 5], [2, 4, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 12 [3, 1, 0, 2, 5, 6, 4, 7] = out464) = true) := by decide +kernel

theorem checked460 : fastSearch 6 11 [3, 0, 1, 5, 7, 6, 4, 2] = out460 :=
  of_decide_eq_true checkedBatch460.1

theorem checked461 : fastSearch 6 11 [0, 3, 5, 1, 7, 6, 4, 2] = out461 :=
  of_decide_eq_true checkedBatch460.2.1

theorem checked462 : fastSearch 6 11 [3, 0, 5, 1, 7, 6, 4, 2] = out462 :=
  of_decide_eq_true checkedBatch460.2.2.1

theorem next463 : fastNext 6 [0, 3, 1, 5, 2, 4, 6, 7] = [[[0, 3], [1, 5], [2], [4], [6], [7]], [[0, 3], [1], [5], [2, 4], [6], [7]], [[0], [3], [1, 5], [2, 4], [6], [7]], [[0, 3], [1, 5], [2, 4, 6], [7]], [[0, 3], [1, 5], [2, 4], [6, 7]], [[0], [3], [1], [5], [2], [4, 6, 7]], [[0, 3], [1, 5], [2], [4, 6, 7]], [[0, 3], [1], [5], [2, 4, 6, 7]], [[0], [3], [1, 5], [2, 4, 6, 7]], [[0, 3], [1, 5], [2, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch460.2.2.2.1

theorem checked464 : fastSearch 6 12 [3, 1, 0, 2, 5, 6, 4, 7] = out464 :=
  of_decide_eq_true checkedBatch460.2.2.2.2

def out465 : List Schedule := []

def out466 : List Schedule := []

def out468 : List Schedule := []

def out469 : List Schedule := []

private theorem checkedBatch465 :
    (decide (fastSearch 6 11 [3, 1, 5, 2, 0, 4, 7, 6] = out465) = true) ∧
    (decide (fastSearch 6 11 [3, 1, 0, 5, 2, 7, 4, 6] = out466) = true) ∧
    (decide (fastNext 6 [3, 1, 0, 2, 5, 4, 7, 6] = [[[3], [1], [0, 2, 5], [4], [7], [6]],
      [[3], [1], [0, 2], [5], [4, 7], [6]],
      [[3], [1], [0], [2, 5], [4, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 11 [3, 1, 0, 2, 5, 7, 6, 4] = out468) = true) ∧
    (decide (fastSearch 6 11 [1, 0, 3, 2, 7, 5, 6, 4] = out469) = true) := by decide +kernel

theorem checked465 : fastSearch 6 11 [3, 1, 5, 2, 0, 4, 7, 6] = out465 :=
  of_decide_eq_true checkedBatch465.1

theorem checked466 : fastSearch 6 11 [3, 1, 0, 5, 2, 7, 4, 6] = out466 :=
  of_decide_eq_true checkedBatch465.2.1

theorem next467 : fastNext 6 [3, 1, 0, 2, 5, 4, 7, 6] = [[[3], [1], [0, 2, 5], [4], [7], [6]], [[3], [1], [0, 2], [5], [4, 7], [6]], [[3], [1], [0], [2, 5], [4, 7], [6]]] :=
  of_decide_eq_true checkedBatch465.2.2.1

theorem checked468 : fastSearch 6 11 [3, 1, 0, 2, 5, 7, 6, 4] = out468 :=
  of_decide_eq_true checkedBatch465.2.2.2.1

theorem checked469 : fastSearch 6 11 [1, 0, 3, 2, 7, 5, 6, 4] = out469 :=
  of_decide_eq_true checkedBatch465.2.2.2.2

def out470 : List Schedule := []

def out471 : List Schedule := []

def out472 : List Schedule := []

def out474 : List Schedule := []

private theorem checkedBatch470 :
    (decide (fastSearch 6 11 [0, 3, 1, 2, 7, 5, 6, 4] = out470) = true) ∧
    (decide (fastSearch 6 11 [0, 1, 3, 7, 5, 2, 6, 4] = out471) = true) ∧
    (decide (fastSearch 6 11 [3, 1, 0, 7, 5, 2, 6, 4] = out472) = true) ∧
    (decide (fastNext 6 [0, 1, 3, 2, 5, 7, 6, 4] = [[[0, 1, 3], [2], [5], [7], [6], [4]],
      [[0, 1], [3], [2, 5], [7], [6], [4]],
      [[0], [1, 3], [2, 5], [7], [6], [4]],
      [[0, 1], [3], [2], [5, 7], [6], [4]],
      [[0], [1, 3], [2], [5, 7], [6], [4]],
      [[0], [1], [3], [2, 5, 7], [6], [4]],
      [[0, 1, 3], [2, 5, 7], [6], [4]]]) = true) ∧
    (decide (fastSearch 6 12 [3, 1, 0, 2, 5, 7, 6, 4] = out474) = true) := by decide +kernel

theorem checked470 : fastSearch 6 11 [0, 3, 1, 2, 7, 5, 6, 4] = out470 :=
  of_decide_eq_true checkedBatch470.1

theorem checked471 : fastSearch 6 11 [0, 1, 3, 7, 5, 2, 6, 4] = out471 :=
  of_decide_eq_true checkedBatch470.2.1

theorem checked472 : fastSearch 6 11 [3, 1, 0, 7, 5, 2, 6, 4] = out472 :=
  of_decide_eq_true checkedBatch470.2.2.1

theorem next473 : fastNext 6 [0, 1, 3, 2, 5, 7, 6, 4] = [[[0, 1, 3], [2], [5], [7], [6], [4]], [[0, 1], [3], [2, 5], [7], [6], [4]], [[0], [1, 3], [2, 5], [7], [6], [4]], [[0, 1], [3], [2], [5, 7], [6], [4]], [[0], [1, 3], [2], [5, 7], [6], [4]], [[0], [1], [3], [2, 5, 7], [6], [4]], [[0, 1, 3], [2, 5, 7], [6], [4]]] :=
  of_decide_eq_true checkedBatch470.2.2.2.1

theorem checked474 : fastSearch 6 12 [3, 1, 0, 2, 5, 7, 6, 4] = out474 :=
  of_decide_eq_true checkedBatch470.2.2.2.2

def out475 : List Schedule := []

def out476 : List Schedule := []

def out477 : List Schedule := []

def out479 : List Schedule := []

private theorem checkedBatch475 :
    (decide (fastSearch 6 12 [1, 0, 3, 5, 2, 7, 6, 4] = out475) = true) ∧
    (decide (fastSearch 6 12 [0, 3, 1, 5, 2, 7, 6, 4] = out476) = true) ∧
    (decide (fastSearch 6 12 [3, 1, 0, 5, 2, 7, 6, 4] = out477) = true) ∧
    (decide (fastNext 6 [0, 1, 3, 2, 5, 4, 6, 7] = [[[0, 1, 3], [2], [5], [4], [6], [7]],
      [[0, 1], [3], [2, 5], [4], [6], [7]],
      [[0], [1, 3], [2, 5], [4], [6], [7]],
      [[0, 1, 3], [2], [5], [4, 6], [7]],
      [[0, 1, 3], [2], [5], [4], [6, 7]],
      [[0], [1], [3], [2], [5], [4, 6, 7]],
      [[0, 1, 3], [2], [5], [4, 6, 7]],
      [[0, 1], [3], [2, 5], [4, 6, 7]],
      [[0], [1, 3], [2, 5], [4, 6, 7]],
      [[0, 1, 3], [2, 5], [4, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 12 [1, 0, 5, 2, 4, 3, 6, 7] = out479) = true) := by decide +kernel

theorem checked475 : fastSearch 6 12 [1, 0, 3, 5, 2, 7, 6, 4] = out475 :=
  of_decide_eq_true checkedBatch475.1

theorem checked476 : fastSearch 6 12 [0, 3, 1, 5, 2, 7, 6, 4] = out476 :=
  of_decide_eq_true checkedBatch475.2.1

theorem checked477 : fastSearch 6 12 [3, 1, 0, 5, 2, 7, 6, 4] = out477 :=
  of_decide_eq_true checkedBatch475.2.2.1

theorem next478 : fastNext 6 [0, 1, 3, 2, 5, 4, 6, 7] = [[[0, 1, 3], [2], [5], [4], [6], [7]], [[0, 1], [3], [2, 5], [4], [6], [7]], [[0], [1, 3], [2, 5], [4], [6], [7]], [[0, 1, 3], [2], [5], [4, 6], [7]], [[0, 1, 3], [2], [5], [4], [6, 7]], [[0], [1], [3], [2], [5], [4, 6, 7]], [[0, 1, 3], [2], [5], [4, 6, 7]], [[0, 1], [3], [2, 5], [4, 6, 7]], [[0], [1, 3], [2, 5], [4, 6, 7]], [[0, 1, 3], [2, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch475.2.2.2.1

theorem checked479 : fastSearch 6 12 [1, 0, 5, 2, 4, 3, 6, 7] = out479 :=
  of_decide_eq_true checkedBatch475.2.2.2.2

end MarkedDeterminantCoverage6
