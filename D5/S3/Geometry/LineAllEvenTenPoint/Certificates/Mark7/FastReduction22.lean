/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction22
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction22.checked440
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out440 : List Schedule := []

def out441 : List Schedule := []

def out442 : List Schedule := []

def out444 : List Schedule := []

private theorem checkedBatch440 :
    (decide (fastSearch 7 10 [2, 1, 4, 6, 0, 7, 5, 3] = out440) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 2, 6, 0, 7, 5, 3] = out441) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 1, 6, 0, 7, 5, 3] = out442) = true) ∧
    (decide (fastNext 7 [1, 2, 4, 0, 6, 3, 5, 7] = [[[1, 2, 4], [0], [6], [3], [5], [7]],
      [[1, 2], [4], [0, 6], [3], [5], [7]],
      [[1], [2, 4], [0, 6], [3], [5], [7]],
      [[1, 2], [4], [0], [6], [3, 5], [7]],
      [[1], [2, 4], [0], [6], [3, 5], [7]],
      [[1], [2], [4], [0, 6], [3, 5], [7]],
      [[1, 2, 4], [0, 6], [3, 5], [7]],
      [[1, 2, 4], [0], [6], [3], [5, 7]],
      [[1, 2, 4], [0], [6], [3, 5, 7]],
      [[1, 2], [4], [0, 6], [3, 5, 7]],
      [[1], [2, 4], [0, 6], [3, 5, 7]],
      [[1, 2, 4], [0, 6], [3, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 1, 4, 0, 6, 3, 7, 5] = out444) = true) := by decide +kernel

theorem checked440 : fastSearch 7 10 [2, 1, 4, 6, 0, 7, 5, 3] = out440 :=
  of_decide_eq_true checkedBatch440.1

theorem checked441 : fastSearch 7 10 [1, 4, 2, 6, 0, 7, 5, 3] = out441 :=
  of_decide_eq_true checkedBatch440.2.1

theorem checked442 : fastSearch 7 10 [4, 2, 1, 6, 0, 7, 5, 3] = out442 :=
  of_decide_eq_true checkedBatch440.2.2.1

theorem next443 : fastNext 7 [1, 2, 4, 0, 6, 3, 5, 7] = [[[1, 2, 4], [0], [6], [3], [5], [7]], [[1, 2], [4], [0, 6], [3], [5], [7]], [[1], [2, 4], [0, 6], [3], [5], [7]], [[1, 2], [4], [0], [6], [3, 5], [7]], [[1], [2, 4], [0], [6], [3, 5], [7]], [[1], [2], [4], [0, 6], [3, 5], [7]], [[1, 2, 4], [0, 6], [3, 5], [7]], [[1, 2, 4], [0], [6], [3], [5, 7]], [[1, 2, 4], [0], [6], [3, 5, 7]], [[1, 2], [4], [0, 6], [3, 5, 7]], [[1], [2, 4], [0, 6], [3, 5, 7]], [[1, 2, 4], [0, 6], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch440.2.2.2.1

theorem checked444 : fastSearch 7 11 [2, 1, 4, 0, 6, 3, 7, 5] = out444 :=
  of_decide_eq_true checkedBatch440.2.2.2.2

def out446 : List Schedule := []

def out447 : List Schedule := []

def out448 : List Schedule := []

private theorem checkedBatch445 :
    (decide (fastNext 7 [1, 2, 0, 4, 3, 6, 5, 7] = [[[1, 2], [0, 4], [3], [6], [5], [7]],
      [[1, 2], [0], [4], [3, 6], [5], [7]],
      [[1], [2], [0, 4], [3, 6], [5], [7]],
      [[1, 2], [0, 4], [3, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 3, 0, 2, 6, 5, 7] = out446) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 0, 3, 6, 2, 5, 7] = out447) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 3, 0, 6, 2, 7, 5] = out448) = true) ∧
    (decide (fastNext 7 [1, 4, 0, 3, 2, 6, 5, 7] = [[[1, 4], [0, 3], [2], [6], [5], [7]],
      [[1, 4], [0], [3], [2, 6], [5], [7]],
      [[1], [4], [0, 3], [2, 6], [5], [7]],
      [[1, 4], [0, 3], [2, 6], [5, 7]]]) = true) := by decide +kernel

theorem next445 : fastNext 7 [1, 2, 0, 4, 3, 6, 5, 7] = [[[1, 2], [0, 4], [3], [6], [5], [7]], [[1, 2], [0], [4], [3, 6], [5], [7]], [[1], [2], [0, 4], [3, 6], [5], [7]], [[1, 2], [0, 4], [3, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch445.1

theorem checked446 : fastSearch 7 10 [4, 1, 3, 0, 2, 6, 5, 7] = out446 :=
  of_decide_eq_true checkedBatch445.2.1

theorem checked447 : fastSearch 7 10 [4, 1, 0, 3, 6, 2, 5, 7] = out447 :=
  of_decide_eq_true checkedBatch445.2.2.1

theorem checked448 : fastSearch 7 10 [4, 1, 3, 0, 6, 2, 7, 5] = out448 :=
  of_decide_eq_true checkedBatch445.2.2.2.1

theorem next449 : fastNext 7 [1, 4, 0, 3, 2, 6, 5, 7] = [[[1, 4], [0, 3], [2], [6], [5], [7]], [[1, 4], [0], [3], [2, 6], [5], [7]], [[1], [4], [0, 3], [2, 6], [5], [7]], [[1, 4], [0, 3], [2, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch445.2.2.2.2

def out450 : List Schedule := []

def out451 : List Schedule := []

def out452 : List Schedule := []

def out453 : List Schedule := []

def out454 : List Schedule := []

private theorem checkedBatch450 :
    (decide (fastSearch 7 10 [4, 1, 2, 0, 6, 3, 5, 7] = out450) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 0, 6, 2, 3, 5, 7] = out451) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 6, 2, 0, 3, 5, 7] = out452) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 0, 6, 2, 5, 3, 7] = out453) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 6, 2, 0, 5, 3, 7] = out454) = true) := by decide +kernel

theorem checked450 : fastSearch 7 10 [4, 1, 2, 0, 6, 3, 5, 7] = out450 :=
  of_decide_eq_true checkedBatch450.1

theorem checked451 : fastSearch 7 10 [4, 1, 0, 6, 2, 3, 5, 7] = out451 :=
  of_decide_eq_true checkedBatch450.2.1

theorem checked452 : fastSearch 7 10 [1, 4, 6, 2, 0, 3, 5, 7] = out452 :=
  of_decide_eq_true checkedBatch450.2.2.1

theorem checked453 : fastSearch 7 10 [1, 4, 0, 6, 2, 5, 3, 7] = out453 :=
  of_decide_eq_true checkedBatch450.2.2.2.1

theorem checked454 : fastSearch 7 10 [4, 1, 6, 2, 0, 5, 3, 7] = out454 :=
  of_decide_eq_true checkedBatch450.2.2.2.2

def out455 : List Schedule := []

def out456 : List Schedule := []

def out457 : List Schedule := []

def out458 : List Schedule := []

def out459 : List Schedule := []

private theorem checkedBatch455 :
    (decide (fastSearch 7 10 [1, 4, 6, 2, 0, 3, 7, 5] = out455) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 2, 0, 6, 7, 5, 3] = out456) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 0, 6, 2, 7, 5, 3] = out457) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 6, 2, 0, 7, 5, 3] = out458) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 6, 2, 0, 7, 5, 3] = out459) = true) := by decide +kernel

theorem checked455 : fastSearch 7 10 [1, 4, 6, 2, 0, 3, 7, 5] = out455 :=
  of_decide_eq_true checkedBatch455.1

theorem checked456 : fastSearch 7 10 [4, 1, 2, 0, 6, 7, 5, 3] = out456 :=
  of_decide_eq_true checkedBatch455.2.1

theorem checked457 : fastSearch 7 10 [4, 1, 0, 6, 2, 7, 5, 3] = out457 :=
  of_decide_eq_true checkedBatch455.2.2.1

theorem checked458 : fastSearch 7 10 [1, 4, 6, 2, 0, 7, 5, 3] = out458 :=
  of_decide_eq_true checkedBatch455.2.2.2.1

theorem checked459 : fastSearch 7 10 [4, 1, 6, 2, 0, 7, 5, 3] = out459 :=
  of_decide_eq_true checkedBatch455.2.2.2.2

end MarkedDeterminantCoverage7
