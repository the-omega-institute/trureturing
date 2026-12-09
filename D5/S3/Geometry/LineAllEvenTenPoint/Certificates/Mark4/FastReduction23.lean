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
set_option Elab.async false

def out460 : List Schedule := [[[[1, 6], [2], [0], [4], [3, 5], [7]], [[6], [1], [2], [0, 4, 5], [3], [7]], [[6], [1], [2, 5], [4], [0], [3, 7]], [[6], [1, 5], [2], [4], [0, 7], [3]], [[6], [5], [1, 2, 4, 7], [0, 3]], [[6], [5, 7], [4], [2], [1, 3], [0]], [[6, 7], [5], [4], [2, 3], [1], [0]]], [[[1], [6], [2], [0], [4], [3, 5, 7]], [[1], [6], [2], [0, 4, 7], [5], [3]], [[1], [6], [2, 7], [4], [0, 5], [3]], [[1, 6, 7], [2, 4], [5], [0], [3]], [[7], [6], [1], [4], [2, 5], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]], [[[1], [6], [2], [0, 4], [3, 5, 7]], [[1, 6], [2], [4], [0, 7], [5], [3]], [[6], [1, 2], [4], [7], [0, 5], [3]], [[6], [2], [1, 4, 7], [5], [0], [3]], [[6], [2], [7], [4], [1, 5], [0, 3]], [[6], [2, 7], [4], [5], [1, 3], [0]], [[6], [7], [2, 4, 5], [3], [1], [0]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

def out461 : List Schedule := []

def out462 : List Schedule := []

def out463 : List Schedule := [[[[1, 2, 6], [0, 4], [5], [7], [3]], [[6], [2], [1], [4], [0, 5, 7], [3]], [[6], [2], [1, 4, 7], [5], [0], [3]], [[6], [2], [7], [4], [1, 5], [0, 3]], [[6], [2, 7], [4], [5], [1, 3], [0]], [[6], [7], [2, 4, 5], [3], [1], [0]], [[6, 7], [5], [4], [2, 3], [1], [0]]], [[[1], [2, 6], [0], [4], [5, 7], [3]], [[1], [6], [2], [0, 4, 7], [5], [3]], [[1], [6], [2, 7], [4], [0, 5], [3]], [[1, 6, 7], [2, 4], [5], [0], [3]], [[7], [6], [1], [4], [2, 5], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

def out464 : List Schedule := []

private theorem checkedBatch460 :
    (decide (fastSearch 4 11 [1, 6, 2, 0, 4, 3, 5, 7] = out460) = true) ∧
    (decide (fastSearch 4 10 [2, 1, 6, 0, 4, 5, 3, 7] = out461) = true) ∧
    (decide (fastSearch 4 10 [2, 1, 0, 6, 4, 5, 7, 3] = out462) = true) ∧
    (decide (fastSearch 4 10 [1, 2, 6, 0, 4, 5, 7, 3] = out463) = true) ∧
    (decide (fastSearch 4 10 [2, 1, 6, 0, 5, 4, 7, 3] = out464) = true) := by decide +kernel

theorem checked460 : fastSearch 4 11 [1, 6, 2, 0, 4, 3, 5, 7] = out460 :=
  of_decide_eq_true checkedBatch460.1

theorem checked461 : fastSearch 4 10 [2, 1, 6, 0, 4, 5, 3, 7] = out461 :=
  of_decide_eq_true checkedBatch460.2.1

theorem checked462 : fastSearch 4 10 [2, 1, 0, 6, 4, 5, 7, 3] = out462 :=
  of_decide_eq_true checkedBatch460.2.2.1

theorem checked463 : fastSearch 4 10 [1, 2, 6, 0, 4, 5, 7, 3] = out463 :=
  of_decide_eq_true checkedBatch460.2.2.2.1

theorem checked464 : fastSearch 4 10 [2, 1, 6, 0, 5, 4, 7, 3] = out464 :=
  of_decide_eq_true checkedBatch460.2.2.2.2

def out466 : List Schedule := [[[[1], [6], [0, 2], [4], [5, 7], [3]], [[1], [6], [2], [0, 4, 7], [5], [3]], [[1], [6], [2, 7], [4], [0, 5], [3]], [[1, 6, 7], [2, 4], [5], [0], [3]], [[7], [6], [1], [4], [2, 5], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

def out467 : List Schedule := []

def out469 : List Schedule := []

private theorem checkedBatch465 :
    (decide (fastNext 4 [1, 2, 0, 6, 4, 5, 3, 7] = [[[1, 2], [0, 6], [4], [5], [3], [7]],
      [[1, 2], [0], [6], [4], [5], [3, 7]],
      [[1], [2], [0, 6], [4], [5], [3, 7]],
      [[1, 2], [0, 6], [4, 5], [3, 7]]]) = true) ∧
    (decide (fastSearch 4 10 [1, 6, 0, 2, 4, 5, 7, 3] = out466) = true) ∧
    (decide (fastSearch 4 10 [1, 6, 0, 5, 4, 2, 7, 3] = out467) = true) ∧
    (decide (fastNext 4 [1, 0, 6, 2, 4, 5, 3, 7] = [[[1], [0], [6], [2, 4, 5], [3], [7]],
      [[1], [0, 6], [2], [4], [5], [3, 7]],
      [[1], [0, 6], [2, 4, 5], [3, 7]]]) = true) ∧
    (decide (fastSearch 4 10 [2, 1, 6, 0, 4, 3, 7, 5] = out469) = true) := by decide +kernel

theorem next465 : fastNext 4 [1, 2, 0, 6, 4, 5, 3, 7] = [[[1, 2], [0, 6], [4], [5], [3], [7]], [[1, 2], [0], [6], [4], [5], [3, 7]], [[1], [2], [0, 6], [4], [5], [3, 7]], [[1, 2], [0, 6], [4, 5], [3, 7]]] :=
  of_decide_eq_true checkedBatch465.1

theorem checked466 : fastSearch 4 10 [1, 6, 0, 2, 4, 5, 7, 3] = out466 :=
  of_decide_eq_true checkedBatch465.2.1

theorem checked467 : fastSearch 4 10 [1, 6, 0, 5, 4, 2, 7, 3] = out467 :=
  of_decide_eq_true checkedBatch465.2.2.1

theorem next468 : fastNext 4 [1, 0, 6, 2, 4, 5, 3, 7] = [[[1], [0], [6], [2, 4, 5], [3], [7]], [[1], [0, 6], [2], [4], [5], [3, 7]], [[1], [0, 6], [2, 4, 5], [3, 7]]] :=
  of_decide_eq_true checkedBatch465.2.2.2.1

theorem checked469 : fastSearch 4 10 [2, 1, 6, 0, 4, 3, 7, 5] = out469 :=
  of_decide_eq_true checkedBatch465.2.2.2.2

def out470 : List Schedule := []

def out471 : List Schedule := []

def out472 : List Schedule := []

def out473 : List Schedule := []

def out474 : List Schedule := [[[[1], [2, 6], [7], [4], [0], [3, 5]], [[1], [6], [2, 7], [4], [0, 5], [3]], [[1, 6, 7], [2, 4], [5], [0], [3]], [[7], [6], [1], [4], [2, 5], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

private theorem checkedBatch470 :
    (decide (fastSearch 4 10 [2, 1, 0, 6, 4, 7, 3, 5] = out470) = true) ∧
    (decide (fastSearch 4 9 [6, 2, 1, 0, 4, 7, 3, 5] = out471) = true) ∧
    (decide (fastSearch 4 9 [6, 2, 1, 4, 0, 7, 3, 5] = out472) = true) ∧
    (decide (fastSearch 4 9 [6, 2, 1, 0, 7, 4, 3, 5] = out473) = true) ∧
    (decide (fastSearch 4 9 [1, 2, 6, 7, 4, 0, 3, 5] = out474) = true) := by decide +kernel

theorem checked470 : fastSearch 4 10 [2, 1, 0, 6, 4, 7, 3, 5] = out470 :=
  of_decide_eq_true checkedBatch470.1

theorem checked471 : fastSearch 4 9 [6, 2, 1, 0, 4, 7, 3, 5] = out471 :=
  of_decide_eq_true checkedBatch470.2.1

theorem checked472 : fastSearch 4 9 [6, 2, 1, 4, 0, 7, 3, 5] = out472 :=
  of_decide_eq_true checkedBatch470.2.2.1

theorem checked473 : fastSearch 4 9 [6, 2, 1, 0, 7, 4, 3, 5] = out473 :=
  of_decide_eq_true checkedBatch470.2.2.2.1

theorem checked474 : fastSearch 4 9 [1, 2, 6, 7, 4, 0, 3, 5] = out474 :=
  of_decide_eq_true checkedBatch470.2.2.2.2

def out475 : List Schedule := []

def out476 : List Schedule := []

def out477 : List Schedule := [[[[1], [6], [2], [0, 4, 7], [5], [3]], [[1], [6], [2, 7], [4], [0, 5], [3]], [[1, 6, 7], [2, 4], [5], [0], [3]], [[7], [6], [1], [4], [2, 5], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

def out478 : List Schedule := []

def out479 : List Schedule := [[[[1], [6], [2, 7], [4], [0, 5], [3]], [[1, 6, 7], [2, 4], [5], [0], [3]], [[7], [6], [1], [4], [2, 5], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

private theorem checkedBatch475 :
    (decide (fastSearch 4 9 [6, 2, 1, 7, 4, 0, 3, 5] = out475) = true) ∧
    (decide (fastSearch 4 9 [2, 1, 6, 0, 4, 7, 5, 3] = out476) = true) ∧
    (decide (fastSearch 4 9 [1, 6, 2, 0, 4, 7, 5, 3] = out477) = true) ∧
    (decide (fastSearch 4 9 [2, 1, 6, 7, 4, 0, 5, 3] = out478) = true) ∧
    (decide (fastSearch 4 9 [1, 6, 2, 7, 4, 0, 5, 3] = out479) = true) := by decide +kernel

theorem checked475 : fastSearch 4 9 [6, 2, 1, 7, 4, 0, 3, 5] = out475 :=
  of_decide_eq_true checkedBatch475.1

theorem checked476 : fastSearch 4 9 [2, 1, 6, 0, 4, 7, 5, 3] = out476 :=
  of_decide_eq_true checkedBatch475.2.1

theorem checked477 : fastSearch 4 9 [1, 6, 2, 0, 4, 7, 5, 3] = out477 :=
  of_decide_eq_true checkedBatch475.2.2.1

theorem checked478 : fastSearch 4 9 [2, 1, 6, 7, 4, 0, 5, 3] = out478 :=
  of_decide_eq_true checkedBatch475.2.2.2.1

theorem checked479 : fastSearch 4 9 [1, 6, 2, 7, 4, 0, 5, 3] = out479 :=
  of_decide_eq_true checkedBatch475.2.2.2.2

end MarkedDeterminantCoverage4
