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
set_option Elab.async false

def out461 : List Schedule := []

def out462 : List Schedule := []

def out463 : List Schedule := []

def out464 : List Schedule := []

private theorem checkedBatch460 :
    (decide (fastNext 5 [0, 2, 4, 3, 1, 7, 5, 6] = [[[0, 2, 4], [3], [1], [7], [5], [6]],
      [[0, 2], [4], [3], [1, 7], [5], [6]],
      [[0], [2, 4], [3], [1, 7], [5], [6]],
      [[0, 2, 4], [3], [1], [7], [5, 6]]]) = true) ∧
    (decide (fastSearch 5 11 [2, 0, 1, 7, 3, 5, 4, 6] = out461) = true) ∧
    (decide (fastSearch 5 11 [0, 2, 7, 3, 1, 5, 4, 6] = out462) = true) ∧
    (decide (fastSearch 5 11 [2, 0, 1, 3, 7, 5, 6, 4] = out463) = true) ∧
    (decide (fastSearch 5 11 [0, 2, 3, 1, 7, 5, 6, 4] = out464) = true) := by decide +kernel

theorem next460 : fastNext 5 [0, 2, 4, 3, 1, 7, 5, 6] = [[[0, 2, 4], [3], [1], [7], [5], [6]], [[0, 2], [4], [3], [1, 7], [5], [6]], [[0], [2, 4], [3], [1, 7], [5], [6]], [[0, 2, 4], [3], [1], [7], [5, 6]]] :=
  of_decide_eq_true checkedBatch460.1

theorem checked461 : fastSearch 5 11 [2, 0, 1, 7, 3, 5, 4, 6] = out461 :=
  of_decide_eq_true checkedBatch460.2.1

theorem checked462 : fastSearch 5 11 [0, 2, 7, 3, 1, 5, 4, 6] = out462 :=
  of_decide_eq_true checkedBatch460.2.2.1

theorem checked463 : fastSearch 5 11 [2, 0, 1, 3, 7, 5, 6, 4] = out463 :=
  of_decide_eq_true checkedBatch460.2.2.2.1

theorem checked464 : fastSearch 5 11 [0, 2, 3, 1, 7, 5, 6, 4] = out464 :=
  of_decide_eq_true checkedBatch460.2.2.2.2

def out465 : List Schedule := []

def out466 : List Schedule := []

def out468 : List Schedule := []

def out469 : List Schedule := []

private theorem checkedBatch465 :
    (decide (fastSearch 5 11 [0, 2, 1, 7, 3, 5, 6, 4] = out465) = true) ∧
    (decide (fastSearch 5 11 [2, 0, 7, 3, 1, 5, 6, 4] = out466) = true) ∧
    (decide (fastNext 5 [0, 2, 1, 3, 7, 5, 4, 6] = [[[0, 2], [1, 3], [7], [5], [4], [6]],
      [[0, 2], [1], [3, 7], [5], [4], [6]],
      [[0], [2], [1, 3, 7], [5], [4], [6]],
      [[0, 2], [1], [3], [7], [5], [4, 6]],
      [[0], [2], [1, 3], [7], [5], [4, 6]],
      [[0], [2], [1], [3, 7], [5], [4, 6]],
      [[0, 2], [1, 3, 7], [5], [4, 6]]]) = true) ∧
    (decide (fastSearch 5 12 [2, 0, 3, 1, 7, 5, 4, 6] = out468) = true) ∧
    (decide (fastSearch 5 12 [2, 0, 1, 7, 5, 4, 3, 6] = out469) = true) := by decide +kernel

theorem checked465 : fastSearch 5 11 [0, 2, 1, 7, 3, 5, 6, 4] = out465 :=
  of_decide_eq_true checkedBatch465.1

theorem checked466 : fastSearch 5 11 [2, 0, 7, 3, 1, 5, 6, 4] = out466 :=
  of_decide_eq_true checkedBatch465.2.1

theorem next467 : fastNext 5 [0, 2, 1, 3, 7, 5, 4, 6] = [[[0, 2], [1, 3], [7], [5], [4], [6]], [[0, 2], [1], [3, 7], [5], [4], [6]], [[0], [2], [1, 3, 7], [5], [4], [6]], [[0, 2], [1], [3], [7], [5], [4, 6]], [[0], [2], [1, 3], [7], [5], [4, 6]], [[0], [2], [1], [3, 7], [5], [4, 6]], [[0, 2], [1, 3, 7], [5], [4, 6]]] :=
  of_decide_eq_true checkedBatch465.2.2.1

theorem checked468 : fastSearch 5 12 [2, 0, 3, 1, 7, 5, 4, 6] = out468 :=
  of_decide_eq_true checkedBatch465.2.2.2.1

theorem checked469 : fastSearch 5 12 [2, 0, 1, 7, 5, 4, 3, 6] = out469 :=
  of_decide_eq_true checkedBatch465.2.2.2.2

def out470 : List Schedule := []

def out471 : List Schedule := []

def out473 : List Schedule := []

def out474 : List Schedule := []

private theorem checkedBatch470 :
    (decide (fastSearch 5 12 [0, 2, 7, 5, 4, 3, 1, 6] = out470) = true) ∧
    (decide (fastSearch 5 12 [2, 0, 7, 5, 4, 3, 1, 6] = out471) = true) ∧
    (decide (fastNext 5 [0, 2, 1, 3, 4, 5, 7, 6] = [[[0, 2], [1, 3], [4], [5], [7], [6]],
      [[0, 2], [1], [3, 4], [5], [7], [6]],
      [[0], [2], [1, 3, 4], [5], [7], [6]],
      [[0, 2], [1, 3, 4, 5], [7], [6]],
      [[0], [2], [1, 3, 4], [5, 7], [6]],
      [[0], [2], [1], [3], [4, 5, 7], [6]],
      [[0, 2], [1, 3], [4, 5, 7], [6]],
      [[0, 2], [1], [3, 4, 5, 7], [6]],
      [[0], [2], [1, 3, 4, 5, 7], [6]],
      [[0, 2], [1, 3, 4, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 5 12 [3, 1, 0, 2, 4, 5, 7, 6] = out473) = true) ∧
    (decide (fastSearch 5 10 [3, 4, 0, 2, 1, 5, 7, 6] = out474) = true) := by decide +kernel

theorem checked470 : fastSearch 5 12 [0, 2, 7, 5, 4, 3, 1, 6] = out470 :=
  of_decide_eq_true checkedBatch470.1

theorem checked471 : fastSearch 5 12 [2, 0, 7, 5, 4, 3, 1, 6] = out471 :=
  of_decide_eq_true checkedBatch470.2.1

theorem next472 : fastNext 5 [0, 2, 1, 3, 4, 5, 7, 6] = [[[0, 2], [1, 3], [4], [5], [7], [6]], [[0, 2], [1], [3, 4], [5], [7], [6]], [[0], [2], [1, 3, 4], [5], [7], [6]], [[0, 2], [1, 3, 4, 5], [7], [6]], [[0], [2], [1, 3, 4], [5, 7], [6]], [[0], [2], [1], [3], [4, 5, 7], [6]], [[0, 2], [1, 3], [4, 5, 7], [6]], [[0, 2], [1], [3, 4, 5, 7], [6]], [[0], [2], [1, 3, 4, 5, 7], [6]], [[0, 2], [1, 3, 4, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch470.2.2.1

theorem checked473 : fastSearch 5 12 [3, 1, 0, 2, 4, 5, 7, 6] = out473 :=
  of_decide_eq_true checkedBatch470.2.2.2.1

theorem checked474 : fastSearch 5 10 [3, 4, 0, 2, 1, 5, 7, 6] = out474 :=
  of_decide_eq_true checkedBatch470.2.2.2.2

def out475 : List Schedule := []

def out476 : List Schedule := [[[[3], [4], [0, 7], [5], [2], [1, 6]], [[3, 4, 7], [0, 5], [2], [6], [1]], [[7], [4], [3, 5], [0, 2, 6], [1]], [[7], [4], [5], [3, 6], [2], [0, 1]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

def out478 : List Schedule := []

def out479 : List Schedule := []

private theorem checkedBatch475 :
    (decide (fastSearch 5 10 [3, 0, 4, 1, 7, 5, 2, 6] = out475) = true) ∧
    (decide (fastSearch 5 10 [3, 4, 0, 7, 5, 2, 1, 6] = out476) = true) ∧
    (decide (fastNext 5 [3, 0, 4, 1, 2, 5, 7, 6] = [[[3], [0, 4], [1, 2], [5], [7], [6]],
      [[3], [0], [4], [1], [2, 5, 7], [6]],
      [[3], [0, 4], [1, 2, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 5 10 [3, 0, 1, 7, 4, 5, 2, 6] = out478) = true) ∧
    (decide (fastSearch 5 10 [0, 3, 7, 4, 1, 5, 2, 6] = out479) = true) := by decide +kernel

theorem checked475 : fastSearch 5 10 [3, 0, 4, 1, 7, 5, 2, 6] = out475 :=
  of_decide_eq_true checkedBatch475.1

theorem checked476 : fastSearch 5 10 [3, 4, 0, 7, 5, 2, 1, 6] = out476 :=
  of_decide_eq_true checkedBatch475.2.1

theorem next477 : fastNext 5 [3, 0, 4, 1, 2, 5, 7, 6] = [[[3], [0, 4], [1, 2], [5], [7], [6]], [[3], [0], [4], [1], [2, 5, 7], [6]], [[3], [0, 4], [1, 2, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch475.2.2.1

theorem checked478 : fastSearch 5 10 [3, 0, 1, 7, 4, 5, 2, 6] = out478 :=
  of_decide_eq_true checkedBatch475.2.2.2.1

theorem checked479 : fastSearch 5 10 [0, 3, 7, 4, 1, 5, 2, 6] = out479 :=
  of_decide_eq_true checkedBatch475.2.2.2.2

end MarkedDeterminantCoverage5
