/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction22
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction22.next440
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out441 : List Schedule := []

def out442 : List Schedule := []

def out443 : List Schedule := []

def out444 : List Schedule := []

private theorem checkedBatch440 :
    (decide (fastNext 6 [3, 0, 5, 1, 2, 4, 6, 7] = [[[3], [0, 5], [1, 2], [4], [6], [7]],
      [[3], [0, 5], [1], [2, 4], [6], [7]],
      [[3], [0], [5], [1, 2, 4], [6], [7]],
      [[3], [0, 5], [1, 2, 4, 6], [7]],
      [[3], [0], [5], [1, 2, 4], [6, 7]],
      [[3], [0], [5], [1], [2], [4, 6, 7]],
      [[3], [0, 5], [1, 2], [4, 6, 7]],
      [[3], [0, 5], [1], [2, 4, 6, 7]],
      [[3], [0], [5], [1, 2, 4, 6, 7]],
      [[3], [0, 5], [1, 2, 4, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 11 [3, 0, 1, 5, 4, 2, 6, 7] = out441) = true) ∧
    (decide (fastSearch 6 10 [5, 3, 0, 1, 4, 2, 6, 7] = out442) = true) ∧
    (decide (fastSearch 6 10 [3, 0, 5, 4, 1, 2, 6, 7] = out443) = true) ∧
    (decide (fastSearch 6 10 [0, 5, 3, 4, 1, 2, 6, 7] = out444) = true) := by decide +kernel

theorem next440 : fastNext 6 [3, 0, 5, 1, 2, 4, 6, 7] = [[[3], [0, 5], [1, 2], [4], [6], [7]], [[3], [0, 5], [1], [2, 4], [6], [7]], [[3], [0], [5], [1, 2, 4], [6], [7]], [[3], [0, 5], [1, 2, 4, 6], [7]], [[3], [0], [5], [1, 2, 4], [6, 7]], [[3], [0], [5], [1], [2], [4, 6, 7]], [[3], [0, 5], [1, 2], [4, 6, 7]], [[3], [0, 5], [1], [2, 4, 6, 7]], [[3], [0], [5], [1, 2, 4, 6, 7]], [[3], [0, 5], [1, 2, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch440.1

theorem checked441 : fastSearch 6 11 [3, 0, 1, 5, 4, 2, 6, 7] = out441 :=
  of_decide_eq_true checkedBatch440.2.1

theorem checked442 : fastSearch 6 10 [5, 3, 0, 1, 4, 2, 6, 7] = out442 :=
  of_decide_eq_true checkedBatch440.2.2.1

theorem checked443 : fastSearch 6 10 [3, 0, 5, 4, 1, 2, 6, 7] = out443 :=
  of_decide_eq_true checkedBatch440.2.2.2.1

theorem checked444 : fastSearch 6 10 [0, 5, 3, 4, 1, 2, 6, 7] = out444 :=
  of_decide_eq_true checkedBatch440.2.2.2.2

def out445 : List Schedule := []

def out446 : List Schedule := []

def out447 : List Schedule := []

def out448 : List Schedule := []

def out449 : List Schedule := []

private theorem checkedBatch445 :
    (decide (fastSearch 6 10 [5, 3, 0, 1, 4, 6, 2, 7] = out445) = true) ∧
    (decide (fastSearch 6 10 [5, 3, 0, 1, 4, 2, 7, 6] = out446) = true) ∧
    (decide (fastSearch 6 10 [0, 3, 5, 1, 4, 7, 6, 2] = out447) = true) ∧
    (decide (fastSearch 6 10 [5, 3, 0, 1, 4, 7, 6, 2] = out448) = true) ∧
    (decide (fastSearch 6 10 [3, 0, 5, 4, 1, 7, 6, 2] = out449) = true) := by decide +kernel

theorem checked445 : fastSearch 6 10 [5, 3, 0, 1, 4, 6, 2, 7] = out445 :=
  of_decide_eq_true checkedBatch445.1

theorem checked446 : fastSearch 6 10 [5, 3, 0, 1, 4, 2, 7, 6] = out446 :=
  of_decide_eq_true checkedBatch445.2.1

theorem checked447 : fastSearch 6 10 [0, 3, 5, 1, 4, 7, 6, 2] = out447 :=
  of_decide_eq_true checkedBatch445.2.2.1

theorem checked448 : fastSearch 6 10 [5, 3, 0, 1, 4, 7, 6, 2] = out448 :=
  of_decide_eq_true checkedBatch445.2.2.2.1

theorem checked449 : fastSearch 6 10 [3, 0, 5, 4, 1, 7, 6, 2] = out449 :=
  of_decide_eq_true checkedBatch445.2.2.2.2

def out450 : List Schedule := []

def out451 : List Schedule := []

def out453 : List Schedule := []

def out454 : List Schedule := []

private theorem checkedBatch450 :
    (decide (fastSearch 6 10 [0, 5, 3, 4, 1, 7, 6, 2] = out450) = true) ∧
    (decide (fastSearch 6 10 [5, 3, 0, 4, 1, 7, 6, 2] = out451) = true) ∧
    (decide (fastNext 6 [0, 3, 5, 1, 4, 2, 6, 7] = [[[0, 3, 5], [1], [4], [2], [6], [7]],
      [[0, 3], [5], [1, 4], [2], [6], [7]],
      [[0], [3, 5], [1, 4], [2], [6], [7]],
      [[0, 3, 5], [1], [4], [2, 6], [7]],
      [[0, 3, 5], [1], [4], [2], [6, 7]],
      [[0], [3], [5], [1], [4], [2, 6, 7]],
      [[0, 3, 5], [1], [4], [2, 6, 7]],
      [[0, 3], [5], [1, 4], [2, 6, 7]],
      [[0], [3, 5], [1, 4], [2, 6, 7]],
      [[0, 3, 5], [1, 4], [2, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 11 [3, 0, 5, 1, 6, 4, 2, 7] = out453) = true) ∧
    (decide (fastSearch 6 10 [3, 5, 0, 4, 1, 2, 7, 6] = out454) = true) := by decide +kernel

theorem checked450 : fastSearch 6 10 [0, 5, 3, 4, 1, 7, 6, 2] = out450 :=
  of_decide_eq_true checkedBatch450.1

theorem checked451 : fastSearch 6 10 [5, 3, 0, 4, 1, 7, 6, 2] = out451 :=
  of_decide_eq_true checkedBatch450.2.1

theorem next452 : fastNext 6 [0, 3, 5, 1, 4, 2, 6, 7] = [[[0, 3, 5], [1], [4], [2], [6], [7]], [[0, 3], [5], [1, 4], [2], [6], [7]], [[0], [3, 5], [1, 4], [2], [6], [7]], [[0, 3, 5], [1], [4], [2, 6], [7]], [[0, 3, 5], [1], [4], [2], [6, 7]], [[0], [3], [5], [1], [4], [2, 6, 7]], [[0, 3, 5], [1], [4], [2, 6, 7]], [[0, 3], [5], [1, 4], [2, 6, 7]], [[0], [3, 5], [1, 4], [2, 6, 7]], [[0, 3, 5], [1, 4], [2, 6, 7]]] :=
  of_decide_eq_true checkedBatch450.2.2.1

theorem checked453 : fastSearch 6 11 [3, 0, 5, 1, 6, 4, 2, 7] = out453 :=
  of_decide_eq_true checkedBatch450.2.2.2.1

theorem checked454 : fastSearch 6 10 [3, 5, 0, 4, 1, 2, 7, 6] = out454 :=
  of_decide_eq_true checkedBatch450.2.2.2.2

def out455 : List Schedule := []

def out456 : List Schedule := []

def out458 : List Schedule := []

def out459 : List Schedule := []

private theorem checkedBatch455 :
    (decide (fastSearch 6 10 [3, 5, 0, 1, 4, 7, 2, 6] = out455) = true) ∧
    (decide (fastSearch 6 10 [3, 0, 5, 4, 1, 7, 2, 6] = out456) = true) ∧
    (decide (fastNext 6 [3, 0, 5, 1, 4, 2, 7, 6] = [[[3], [0, 5], [1, 4], [2], [7], [6]],
      [[3], [0, 5], [1], [4], [2, 7], [6]],
      [[3], [0], [5], [1, 4], [2, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 11 [0, 3, 1, 5, 2, 7, 6, 4] = out458) = true) ∧
    (decide (fastSearch 6 11 [3, 0, 5, 1, 2, 7, 6, 4] = out459) = true) := by decide +kernel

theorem checked455 : fastSearch 6 10 [3, 5, 0, 1, 4, 7, 2, 6] = out455 :=
  of_decide_eq_true checkedBatch455.1

theorem checked456 : fastSearch 6 10 [3, 0, 5, 4, 1, 7, 2, 6] = out456 :=
  of_decide_eq_true checkedBatch455.2.1

theorem next457 : fastNext 6 [3, 0, 5, 1, 4, 2, 7, 6] = [[[3], [0, 5], [1, 4], [2], [7], [6]], [[3], [0, 5], [1], [4], [2, 7], [6]], [[3], [0], [5], [1, 4], [2, 7], [6]]] :=
  of_decide_eq_true checkedBatch455.2.2.1

theorem checked458 : fastSearch 6 11 [0, 3, 1, 5, 2, 7, 6, 4] = out458 :=
  of_decide_eq_true checkedBatch455.2.2.2.1

theorem checked459 : fastSearch 6 11 [3, 0, 5, 1, 2, 7, 6, 4] = out459 :=
  of_decide_eq_true checkedBatch455.2.2.2.2

end MarkedDeterminantCoverage6
