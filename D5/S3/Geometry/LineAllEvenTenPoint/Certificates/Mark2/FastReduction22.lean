/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction22
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction22.checked440
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out440 : List Schedule := []

def out442 : List Schedule := []

def out443 : List Schedule := []

def out444 : List Schedule := []

private theorem checkedBatch440 :
    (decide (fastSearch 2 11 [1, 2, 0, 7, 3, 5, 6, 4] = out440) = true) ∧
    (decide (fastNext 2 [1, 2, 0, 3, 7, 5, 4, 6] = [[[1], [2], [0, 3, 7], [5], [4], [6]],
      [[1, 2], [0, 3, 7], [5], [4], [6]],
      [[1], [2], [0, 3], [7], [5], [4, 6]],
      [[1], [2], [0], [3, 7], [5], [4, 6]]]) = true) ∧
    (decide (fastSearch 2 12 [1, 0, 3, 2, 7, 5, 4, 6] = out442) = true) ∧
    (decide (fastSearch 2 12 [1, 3, 2, 0, 7, 5, 4, 6] = out443) = true) ∧
    (decide (fastSearch 2 12 [1, 2, 0, 7, 5, 4, 3, 6] = out444) = true) := by decide +kernel

theorem checked440 : fastSearch 2 11 [1, 2, 0, 7, 3, 5, 6, 4] = out440 :=
  of_decide_eq_true checkedBatch440.1

theorem next441 : fastNext 2 [1, 2, 0, 3, 7, 5, 4, 6] = [[[1], [2], [0, 3, 7], [5], [4], [6]], [[1, 2], [0, 3, 7], [5], [4], [6]], [[1], [2], [0, 3], [7], [5], [4, 6]], [[1], [2], [0], [3, 7], [5], [4, 6]]] :=
  of_decide_eq_true checkedBatch440.2.1

theorem checked442 : fastSearch 2 12 [1, 0, 3, 2, 7, 5, 4, 6] = out442 :=
  of_decide_eq_true checkedBatch440.2.2.1

theorem checked443 : fastSearch 2 12 [1, 3, 2, 0, 7, 5, 4, 6] = out443 :=
  of_decide_eq_true checkedBatch440.2.2.2.1

theorem checked444 : fastSearch 2 12 [1, 2, 0, 7, 5, 4, 3, 6] = out444 :=
  of_decide_eq_true checkedBatch440.2.2.2.2

def out445 : List Schedule := []

def out446 : List Schedule := []

def out448 : List Schedule := []

def out449 : List Schedule := []

private theorem checkedBatch445 :
    (decide (fastSearch 2 12 [1, 0, 7, 5, 4, 3, 2, 6] = out445) = true) ∧
    (decide (fastSearch 2 12 [1, 7, 5, 4, 3, 2, 0, 6] = out446) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 3, 4, 5, 7, 6] = [[[1], [0, 2, 3], [4], [5], [7], [6]],
      [[1], [0], [2], [3, 4, 5], [7], [6]],
      [[1], [0, 2], [3, 4, 5], [7], [6]],
      [[1], [0, 2, 3, 4, 5], [7], [6]],
      [[1], [0], [2], [3, 4], [5, 7], [6]],
      [[1], [0, 2, 3, 4], [5, 7], [6]],
      [[1], [0], [2], [3], [4, 5, 7], [6]],
      [[1], [0, 2], [3], [4, 5, 7], [6]],
      [[1], [0], [2, 3], [4, 5, 7], [6]],
      [[1], [0, 2, 3], [4, 5, 7], [6]],
      [[1], [0, 2], [3, 4, 5, 7], [6]],
      [[1], [0], [2, 3, 4, 5, 7], [6]],
      [[1], [0, 2, 3, 4, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 2 13 [3, 2, 1, 0, 4, 5, 7, 6] = out448) = true) ∧
    (decide (fastSearch 2 11 [4, 0, 2, 3, 1, 5, 7, 6] = out449) = true) := by decide +kernel

theorem checked445 : fastSearch 2 12 [1, 0, 7, 5, 4, 3, 2, 6] = out445 :=
  of_decide_eq_true checkedBatch445.1

theorem checked446 : fastSearch 2 12 [1, 7, 5, 4, 3, 2, 0, 6] = out446 :=
  of_decide_eq_true checkedBatch445.2.1

theorem next447 : fastNext 2 [1, 0, 2, 3, 4, 5, 7, 6] = [[[1], [0, 2, 3], [4], [5], [7], [6]], [[1], [0], [2], [3, 4, 5], [7], [6]], [[1], [0, 2], [3, 4, 5], [7], [6]], [[1], [0, 2, 3, 4, 5], [7], [6]], [[1], [0], [2], [3, 4], [5, 7], [6]], [[1], [0, 2, 3, 4], [5, 7], [6]], [[1], [0], [2], [3], [4, 5, 7], [6]], [[1], [0, 2], [3], [4, 5, 7], [6]], [[1], [0], [2, 3], [4, 5, 7], [6]], [[1], [0, 2, 3], [4, 5, 7], [6]], [[1], [0, 2], [3, 4, 5, 7], [6]], [[1], [0], [2, 3, 4, 5, 7], [6]], [[1], [0, 2, 3, 4, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch445.2.2.1

theorem checked448 : fastSearch 2 13 [3, 2, 1, 0, 4, 5, 7, 6] = out448 :=
  of_decide_eq_true checkedBatch445.2.2.2.1

theorem checked449 : fastSearch 2 11 [4, 0, 2, 3, 1, 5, 7, 6] = out449 :=
  of_decide_eq_true checkedBatch445.2.2.2.2

def out450 : List Schedule := [[[[4], [0], [2], [1, 5], [3, 7], [6]], [[4], [0], [2], [5], [1, 7], [3, 6]], [[4], [0, 2, 5, 7], [1, 6], [3]], [[4, 7], [5], [2], [0, 6], [1], [3]], [[7], [4], [5], [2, 6], [0, 1, 3]], [[7], [4, 5, 6], [2, 3], [1], [0]]]]

def out451 : List Schedule := []

def out452 : List Schedule := []

def out453 : List Schedule := []

def out454 : List Schedule := []

private theorem checkedBatch450 :
    (decide (fastSearch 2 11 [4, 0, 2, 1, 5, 3, 7, 6] = out450) = true) ∧
    (decide (fastSearch 2 11 [0, 4, 2, 5, 3, 1, 7, 6] = out451) = true) ∧
    (decide (fastSearch 2 11 [4, 0, 2, 1, 3, 7, 5, 6] = out452) = true) ∧
    (decide (fastSearch 2 11 [0, 4, 2, 3, 1, 7, 5, 6] = out453) = true) ∧
    (decide (fastSearch 2 11 [0, 4, 2, 1, 7, 5, 3, 6] = out454) = true) := by decide +kernel

theorem checked450 : fastSearch 2 11 [4, 0, 2, 1, 5, 3, 7, 6] = out450 :=
  of_decide_eq_true checkedBatch450.1

theorem checked451 : fastSearch 2 11 [0, 4, 2, 5, 3, 1, 7, 6] = out451 :=
  of_decide_eq_true checkedBatch450.2.1

theorem checked452 : fastSearch 2 11 [4, 0, 2, 1, 3, 7, 5, 6] = out452 :=
  of_decide_eq_true checkedBatch450.2.2.1

theorem checked453 : fastSearch 2 11 [0, 4, 2, 3, 1, 7, 5, 6] = out453 :=
  of_decide_eq_true checkedBatch450.2.2.2.1

theorem checked454 : fastSearch 2 11 [0, 4, 2, 1, 7, 5, 3, 6] = out454 :=
  of_decide_eq_true checkedBatch450.2.2.2.2

def out456 : List Schedule := []

def out457 : List Schedule := []

def out458 : List Schedule := []

def out459 : List Schedule := []

private theorem checkedBatch455 :
    (decide (fastNext 2 [0, 4, 2, 1, 3, 5, 7, 6] = [[[0, 4], [2], [1, 3], [5], [7], [6]],
      [[0, 4], [2], [1], [3, 5], [7], [6]],
      [[0], [4], [2], [1, 3, 5], [7], [6]],
      [[0, 4], [2], [1], [3], [5, 7], [6]],
      [[0], [4], [2], [1, 3], [5, 7], [6]],
      [[0], [4], [2], [1], [3, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 2 12 [4, 2, 1, 0, 5, 3, 7, 6] = out456) = true) ∧
    (decide (fastSearch 2 12 [4, 2, 1, 0, 3, 7, 5, 6] = out457) = true) ∧
    (decide (fastSearch 2 11 [1, 0, 2, 7, 4, 5, 3, 6] = out458) = true) ∧
    (decide (fastSearch 2 11 [7, 4, 2, 1, 0, 5, 3, 6] = out459) = true) := by decide +kernel

theorem next455 : fastNext 2 [0, 4, 2, 1, 3, 5, 7, 6] = [[[0, 4], [2], [1, 3], [5], [7], [6]], [[0, 4], [2], [1], [3, 5], [7], [6]], [[0], [4], [2], [1, 3, 5], [7], [6]], [[0, 4], [2], [1], [3], [5, 7], [6]], [[0], [4], [2], [1, 3], [5, 7], [6]], [[0], [4], [2], [1], [3, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch455.1

theorem checked456 : fastSearch 2 12 [4, 2, 1, 0, 5, 3, 7, 6] = out456 :=
  of_decide_eq_true checkedBatch455.2.1

theorem checked457 : fastSearch 2 12 [4, 2, 1, 0, 3, 7, 5, 6] = out457 :=
  of_decide_eq_true checkedBatch455.2.2.1

theorem checked458 : fastSearch 2 11 [1, 0, 2, 7, 4, 5, 3, 6] = out458 :=
  of_decide_eq_true checkedBatch455.2.2.2.1

theorem checked459 : fastSearch 2 11 [7, 4, 2, 1, 0, 5, 3, 6] = out459 :=
  of_decide_eq_true checkedBatch455.2.2.2.2

end MarkedDeterminantCoverage2
