/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction22
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction22.checked440
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out440 : List Schedule := []

def out441 : List Schedule := []

def out442 : List Schedule := []

def out444 : List Schedule := []

private theorem checkedBatch440 :
    (decide (fastSearch 1 11 [1, 3, 0, 6, 2, 5, 7, 4] = out440) = true) ∧
    (decide (fastSearch 1 11 [1, 3, 0, 2, 6, 7, 5, 4] = out441) = true) ∧
    (decide (fastSearch 1 11 [1, 0, 3, 6, 2, 7, 5, 4] = out442) = true) ∧
    (decide (fastNext 1 [1, 0, 3, 2, 6, 5, 7, 4] = [[[1], [0, 3], [2, 6], [5], [7], [4]],
      [[1], [0, 3], [2], [6], [5, 7], [4]],
      [[1], [0], [3], [2, 6], [5, 7], [4]]]) = true) ∧
    (decide (fastSearch 1 11 [1, 6, 2, 0, 3, 5, 7, 4] = out444) = true) := by decide +kernel

theorem checked440 : fastSearch 1 11 [1, 3, 0, 6, 2, 5, 7, 4] = out440 :=
  of_decide_eq_true checkedBatch440.1

theorem checked441 : fastSearch 1 11 [1, 3, 0, 2, 6, 7, 5, 4] = out441 :=
  of_decide_eq_true checkedBatch440.2.1

theorem checked442 : fastSearch 1 11 [1, 0, 3, 6, 2, 7, 5, 4] = out442 :=
  of_decide_eq_true checkedBatch440.2.2.1

theorem next443 : fastNext 1 [1, 0, 3, 2, 6, 5, 7, 4] = [[[1], [0, 3], [2, 6], [5], [7], [4]], [[1], [0, 3], [2], [6], [5, 7], [4]], [[1], [0], [3], [2, 6], [5, 7], [4]]] :=
  of_decide_eq_true checkedBatch440.2.2.2.1

theorem checked444 : fastSearch 1 11 [1, 6, 2, 0, 3, 5, 7, 4] = out444 :=
  of_decide_eq_true checkedBatch440.2.2.2.2

def out445 : List Schedule := []

def out446 : List Schedule := []

def out447 : List Schedule := []

def out449 : List Schedule := []

private theorem checkedBatch445 :
    (decide (fastSearch 1 10 [1, 6, 0, 5, 2, 3, 7, 4] = out445) = true) ∧
    (decide (fastSearch 1 10 [1, 6, 0, 2, 5, 7, 3, 4] = out446) = true) ∧
    (decide (fastSearch 1 10 [1, 0, 6, 5, 2, 7, 3, 4] = out447) = true) ∧
    (decide (fastNext 1 [1, 0, 6, 2, 5, 3, 7, 4] = [[[1], [0, 6], [2, 5], [3], [7], [4]],
      [[1], [0, 6], [2], [5], [3, 7], [4]],
      [[1], [0], [6], [2, 5], [3, 7], [4]]]) = true) ∧
    (decide (fastSearch 1 11 [1, 0, 6, 2, 3, 7, 5, 4] = out449) = true) := by decide +kernel

theorem checked445 : fastSearch 1 10 [1, 6, 0, 5, 2, 3, 7, 4] = out445 :=
  of_decide_eq_true checkedBatch445.1

theorem checked446 : fastSearch 1 10 [1, 6, 0, 2, 5, 7, 3, 4] = out446 :=
  of_decide_eq_true checkedBatch445.2.1

theorem checked447 : fastSearch 1 10 [1, 0, 6, 5, 2, 7, 3, 4] = out447 :=
  of_decide_eq_true checkedBatch445.2.2.1

theorem next448 : fastNext 1 [1, 0, 6, 2, 5, 3, 7, 4] = [[[1], [0, 6], [2, 5], [3], [7], [4]], [[1], [0, 6], [2], [5], [3, 7], [4]], [[1], [0], [6], [2, 5], [3, 7], [4]]] :=
  of_decide_eq_true checkedBatch445.2.2.2.1

theorem checked449 : fastSearch 1 11 [1, 0, 6, 2, 3, 7, 5, 4] = out449 :=
  of_decide_eq_true checkedBatch445.2.2.2.2

def out450 : List Schedule := []

def out453 : List Schedule := []

def out454 : List Schedule := []

private theorem checkedBatch450 :
    (decide (fastSearch 1 11 [1, 6, 2, 0, 7, 5, 3, 4] = out450) = true) ∧
    (decide (fastNext 1 [1, 0, 2, 6, 3, 5, 7, 4] = [[[1], [0, 2, 6], [3], [5], [7], [4]],
      [[1], [0, 2], [6], [3, 5], [7], [4]],
      [[1], [0], [2, 6], [3, 5], [7], [4]],
      [[1], [0, 2], [6], [3], [5, 7], [4]],
      [[1], [0], [2, 6], [3], [5, 7], [4]],
      [[1], [0], [2], [6], [3, 5, 7], [4]],
      [[1], [0, 2, 6], [3, 5, 7], [4]]]) = true) ∧
    (decide (fastNext 1 [1, 0, 2, 3, 6, 5, 4, 7] = [[[1], [0, 2, 3], [6], [5], [4], [7]],
      [[1], [0, 2], [3, 6], [5], [4], [7]],
      [[1], [0], [2, 3, 6], [5], [4], [7]],
      [[1], [0, 2], [3], [6], [5], [4, 7]],
      [[1], [0], [2, 3], [6], [5], [4, 7]],
      [[1], [0], [2], [3, 6], [5], [4, 7]]]) = true) ∧
    (decide (fastSearch 1 13 [0, 2, 1, 3, 6, 5, 4, 7] = out453) = true) ∧
    (decide (fastSearch 1 13 [2, 1, 0, 3, 6, 5, 4, 7] = out454) = true) := by decide +kernel

theorem checked450 : fastSearch 1 11 [1, 6, 2, 0, 7, 5, 3, 4] = out450 :=
  of_decide_eq_true checkedBatch450.1

theorem next451 : fastNext 1 [1, 0, 2, 6, 3, 5, 7, 4] = [[[1], [0, 2, 6], [3], [5], [7], [4]], [[1], [0, 2], [6], [3, 5], [7], [4]], [[1], [0], [2, 6], [3, 5], [7], [4]], [[1], [0, 2], [6], [3], [5, 7], [4]], [[1], [0], [2, 6], [3], [5, 7], [4]], [[1], [0], [2], [6], [3, 5, 7], [4]], [[1], [0, 2, 6], [3, 5, 7], [4]]] :=
  of_decide_eq_true checkedBatch450.2.1

theorem next452 : fastNext 1 [1, 0, 2, 3, 6, 5, 4, 7] = [[[1], [0, 2, 3], [6], [5], [4], [7]], [[1], [0, 2], [3, 6], [5], [4], [7]], [[1], [0], [2, 3, 6], [5], [4], [7]], [[1], [0, 2], [3], [6], [5], [4, 7]], [[1], [0], [2, 3], [6], [5], [4, 7]], [[1], [0], [2], [3, 6], [5], [4, 7]]] :=
  of_decide_eq_true checkedBatch450.2.2.1

theorem checked453 : fastSearch 1 13 [0, 2, 1, 3, 6, 5, 4, 7] = out453 :=
  of_decide_eq_true checkedBatch450.2.2.2.1

theorem checked454 : fastSearch 1 13 [2, 1, 0, 3, 6, 5, 4, 7] = out454 :=
  of_decide_eq_true checkedBatch450.2.2.2.2

def out455 : List Schedule := []

def out456 : List Schedule := []

def out457 : List Schedule := []

def out458 : List Schedule := []

def out459 : List Schedule := []

private theorem checkedBatch455 :
    (decide (fastSearch 1 13 [0, 3, 2, 1, 6, 5, 4, 7] = out455) = true) ∧
    (decide (fastSearch 1 13 [3, 2, 1, 0, 6, 5, 4, 7] = out456) = true) ∧
    (decide (fastSearch 1 13 [1, 0, 2, 6, 5, 4, 3, 7] = out457) = true) ∧
    (decide (fastSearch 1 13 [0, 2, 1, 6, 5, 4, 3, 7] = out458) = true) ∧
    (decide (fastSearch 1 13 [2, 1, 0, 6, 5, 4, 3, 7] = out459) = true) := by decide +kernel

theorem checked455 : fastSearch 1 13 [0, 3, 2, 1, 6, 5, 4, 7] = out455 :=
  of_decide_eq_true checkedBatch455.1

theorem checked456 : fastSearch 1 13 [3, 2, 1, 0, 6, 5, 4, 7] = out456 :=
  of_decide_eq_true checkedBatch455.2.1

theorem checked457 : fastSearch 1 13 [1, 0, 2, 6, 5, 4, 3, 7] = out457 :=
  of_decide_eq_true checkedBatch455.2.2.1

theorem checked458 : fastSearch 1 13 [0, 2, 1, 6, 5, 4, 3, 7] = out458 :=
  of_decide_eq_true checkedBatch455.2.2.2.1

theorem checked459 : fastSearch 1 13 [2, 1, 0, 6, 5, 4, 3, 7] = out459 :=
  of_decide_eq_true checkedBatch455.2.2.2.2

end MarkedDeterminantCoverage1
