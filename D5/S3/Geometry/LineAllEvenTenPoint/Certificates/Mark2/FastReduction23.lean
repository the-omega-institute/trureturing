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
set_option Elab.async false

def out460 : List Schedule := []

def out461 : List Schedule := []

def out462 : List Schedule := []

def out463 : List Schedule := []

def out464 : List Schedule := []

private theorem checkedBatch460 :
    (decide (fastSearch 2 11 [1, 0, 2, 4, 7, 5, 6, 3] = out460) = true) ∧
    (decide (fastSearch 2 11 [4, 2, 1, 0, 7, 5, 6, 3] = out461) = true) ∧
    (decide (fastSearch 2 11 [0, 1, 2, 7, 4, 5, 6, 3] = out462) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 0, 7, 4, 5, 6, 3] = out463) = true) ∧
    (decide (fastSearch 2 11 [1, 0, 7, 4, 2, 5, 6, 3] = out464) = true) := by decide +kernel

theorem checked460 : fastSearch 2 11 [1, 0, 2, 4, 7, 5, 6, 3] = out460 :=
  of_decide_eq_true checkedBatch460.1

theorem checked461 : fastSearch 2 11 [4, 2, 1, 0, 7, 5, 6, 3] = out461 :=
  of_decide_eq_true checkedBatch460.2.1

theorem checked462 : fastSearch 2 11 [0, 1, 2, 7, 4, 5, 6, 3] = out462 :=
  of_decide_eq_true checkedBatch460.2.2.1

theorem checked463 : fastSearch 2 11 [2, 1, 0, 7, 4, 5, 6, 3] = out463 :=
  of_decide_eq_true checkedBatch460.2.2.2.1

theorem checked464 : fastSearch 2 11 [1, 0, 7, 4, 2, 5, 6, 3] = out464 :=
  of_decide_eq_true checkedBatch460.2.2.2.2

def out465 : List Schedule := []

def out466 : List Schedule := []

def out468 : List Schedule := []

def out469 : List Schedule := []

private theorem checkedBatch465 :
    (decide (fastSearch 2 11 [0, 7, 4, 2, 1, 5, 6, 3] = out465) = true) ∧
    (decide (fastSearch 2 11 [7, 4, 2, 1, 0, 5, 6, 3] = out466) = true) ∧
    (decide (fastNext 2 [0, 1, 2, 4, 7, 5, 3, 6] = [[[0], [1, 2, 4], [7], [5], [3], [6]],
      [[0, 1], [2], [4, 7], [5], [3], [6]],
      [[0, 1, 2, 4, 7], [5], [3], [6]],
      [[0, 1], [2], [4], [7], [5], [3, 6]],
      [[0, 1, 2, 4], [7], [5], [3, 6]],
      [[0], [1], [2], [4, 7], [5], [3, 6]],
      [[0, 1, 2], [4, 7], [5], [3, 6]],
      [[0, 1], [2, 4, 7], [5], [3, 6]],
      [[0], [1, 2, 4, 7], [5], [3, 6]],
      [[0, 1, 2, 4, 7], [5], [3, 6]]]) = true) ∧
    (decide (fastSearch 2 11 [0, 2, 7, 4, 1, 5, 3, 6] = out468) = true) ∧
    (decide (fastSearch 2 11 [2, 0, 7, 4, 1, 5, 3, 6] = out469) = true) := by decide +kernel

theorem checked465 : fastSearch 2 11 [0, 7, 4, 2, 1, 5, 6, 3] = out465 :=
  of_decide_eq_true checkedBatch465.1

theorem checked466 : fastSearch 2 11 [7, 4, 2, 1, 0, 5, 6, 3] = out466 :=
  of_decide_eq_true checkedBatch465.2.1

theorem next467 : fastNext 2 [0, 1, 2, 4, 7, 5, 3, 6] = [[[0], [1, 2, 4], [7], [5], [3], [6]], [[0, 1], [2], [4, 7], [5], [3], [6]], [[0, 1, 2, 4, 7], [5], [3], [6]], [[0, 1], [2], [4], [7], [5], [3, 6]], [[0, 1, 2, 4], [7], [5], [3, 6]], [[0], [1], [2], [4, 7], [5], [3, 6]], [[0, 1, 2], [4, 7], [5], [3, 6]], [[0, 1], [2, 4, 7], [5], [3, 6]], [[0], [1, 2, 4, 7], [5], [3, 6]], [[0, 1, 2, 4, 7], [5], [3, 6]]] :=
  of_decide_eq_true checkedBatch465.2.2.1

theorem checked468 : fastSearch 2 11 [0, 2, 7, 4, 1, 5, 3, 6] = out468 :=
  of_decide_eq_true checkedBatch465.2.2.2.1

theorem checked469 : fastSearch 2 11 [2, 0, 7, 4, 1, 5, 3, 6] = out469 :=
  of_decide_eq_true checkedBatch465.2.2.2.2

def out470 : List Schedule := []

def out471 : List Schedule := []

def out473 : List Schedule := []

def out474 : List Schedule := []

private theorem checkedBatch470 :
    (decide (fastSearch 2 11 [0, 2, 4, 1, 7, 5, 6, 3] = out470) = true) ∧
    (decide (fastSearch 2 11 [0, 2, 1, 7, 4, 5, 6, 3] = out471) = true) ∧
    (decide (fastNext 2 [0, 2, 1, 4, 7, 5, 3, 6] = [[[0], [2], [1, 4, 7], [5], [3], [6]],
      [[0, 2], [1, 4, 7], [5], [3], [6]],
      [[0], [2], [1, 4], [7], [5], [3, 6]],
      [[0], [2], [1], [4, 7], [5], [3, 6]]]) = true) ∧
    (decide (fastSearch 2 12 [2, 1, 0, 4, 7, 5, 3, 6] = out473) = true) ∧
    (decide (fastSearch 2 11 [4, 1, 0, 2, 7, 5, 3, 6] = out474) = true) := by decide +kernel

theorem checked470 : fastSearch 2 11 [0, 2, 4, 1, 7, 5, 6, 3] = out470 :=
  of_decide_eq_true checkedBatch470.1

theorem checked471 : fastSearch 2 11 [0, 2, 1, 7, 4, 5, 6, 3] = out471 :=
  of_decide_eq_true checkedBatch470.2.1

theorem next472 : fastNext 2 [0, 2, 1, 4, 7, 5, 3, 6] = [[[0], [2], [1, 4, 7], [5], [3], [6]], [[0, 2], [1, 4, 7], [5], [3], [6]], [[0], [2], [1, 4], [7], [5], [3, 6]], [[0], [2], [1], [4, 7], [5], [3, 6]]] :=
  of_decide_eq_true checkedBatch470.2.2.1

theorem checked473 : fastSearch 2 12 [2, 1, 0, 4, 7, 5, 3, 6] = out473 :=
  of_decide_eq_true checkedBatch470.2.2.2.1

theorem checked474 : fastSearch 2 11 [4, 1, 0, 2, 7, 5, 3, 6] = out474 :=
  of_decide_eq_true checkedBatch470.2.2.2.2

def out475 : List Schedule := [[[[4], [1], [0, 7], [2], [5], [3, 6]], [[4], [1], [7], [0, 2, 5], [6], [3]], [[4], [1, 7], [5], [2], [0, 6], [3]], [[4], [7], [1, 5], [2], [6], [0, 3]], [[4], [7], [5], [1, 2, 6], [3], [0]], [[4, 7], [5], [6], [2], [1, 3], [0]], [[7], [4, 5, 6], [2, 3], [1], [0]]], [[[4], [1], [0, 7], [2], [5], [3, 6]], [[4], [1, 7], [0, 2, 5, 6], [3]], [[4, 7], [1, 6], [5], [2], [0], [3]], [[7], [4, 6], [1, 5], [2], [0], [3]], [[7], [6], [4, 5], [1], [2], [0, 3]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

def out476 : List Schedule := []

def out477 : List Schedule := [[[[0], [4], [1, 2, 7], [5], [6], [3]], [[0, 4], [7], [2], [1, 5], [6], [3]], [[4], [0, 7], [2], [5], [1, 6], [3]], [[4], [7], [0, 2, 5], [6], [1], [3]], [[4, 7], [5], [2], [0, 6], [1], [3]], [[7], [4], [5], [2, 6], [0, 1, 3]], [[7], [4, 5, 6], [2, 3], [1], [0]]]]

def out479 : List Schedule := []

private theorem checkedBatch475 :
    (decide (fastSearch 2 11 [4, 1, 0, 7, 2, 5, 3, 6] = out475) = true) ∧
    (decide (fastSearch 2 11 [1, 0, 4, 2, 7, 5, 6, 3] = out476) = true) ∧
    (decide (fastSearch 2 11 [0, 4, 1, 2, 7, 5, 6, 3] = out477) = true) ∧
    (decide (fastNext 2 [0, 1, 4, 2, 7, 5, 3, 6] = [[[0, 1, 4], [2], [7], [5], [3], [6]],
      [[0, 1, 4], [2, 7], [5], [3], [6]],
      [[0, 1], [4], [2], [7], [5], [3, 6]],
      [[0], [1, 4], [2], [7], [5], [3, 6]]]) = true) ∧
    (decide (fastSearch 2 12 [0, 4, 2, 1, 7, 5, 3, 6] = out479) = true) := by decide +kernel

theorem checked475 : fastSearch 2 11 [4, 1, 0, 7, 2, 5, 3, 6] = out475 :=
  of_decide_eq_true checkedBatch475.1

theorem checked476 : fastSearch 2 11 [1, 0, 4, 2, 7, 5, 6, 3] = out476 :=
  of_decide_eq_true checkedBatch475.2.1

theorem checked477 : fastSearch 2 11 [0, 4, 1, 2, 7, 5, 6, 3] = out477 :=
  of_decide_eq_true checkedBatch475.2.2.1

theorem next478 : fastNext 2 [0, 1, 4, 2, 7, 5, 3, 6] = [[[0, 1, 4], [2], [7], [5], [3], [6]], [[0, 1, 4], [2, 7], [5], [3], [6]], [[0, 1], [4], [2], [7], [5], [3, 6]], [[0], [1, 4], [2], [7], [5], [3, 6]]] :=
  of_decide_eq_true checkedBatch475.2.2.2.1

theorem checked479 : fastSearch 2 12 [0, 4, 2, 1, 7, 5, 3, 6] = out479 :=
  of_decide_eq_true checkedBatch475.2.2.2.2

end MarkedDeterminantCoverage2
