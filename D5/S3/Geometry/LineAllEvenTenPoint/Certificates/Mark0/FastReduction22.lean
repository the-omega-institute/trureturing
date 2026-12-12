/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction22
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction22.next440
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out441 : List Schedule := []

def out442 : List Schedule := []

def out443 : List Schedule := []

def out444 : List Schedule := []

private theorem checkedBatch440 :
    (decide (fastNext 0 [0, 2, 1, 5, 3, 4, 7, 6] = [[[0], [2], [1, 5], [3, 4], [7], [6]],
      [[0], [2], [1, 5], [3], [4, 7], [6]],
      [[0], [2], [1], [5], [3, 4, 7], [6]],
      [[0, 2], [1], [5], [3, 4, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 12 [0, 2, 1, 3, 5, 7, 6, 4] = out441) = true) ∧
    (decide (fastSearch 0 12 [2, 0, 1, 3, 5, 7, 6, 4] = out442) = true) ∧
    (decide (fastSearch 0 12 [0, 2, 5, 3, 1, 7, 6, 4] = out443) = true) ∧
    (decide (fastSearch 0 12 [2, 0, 5, 3, 1, 7, 6, 4] = out444) = true) := by decide +kernel

theorem next440 : fastNext 0 [0, 2, 1, 5, 3, 4, 7, 6] = [[[0], [2], [1, 5], [3, 4], [7], [6]], [[0], [2], [1, 5], [3], [4, 7], [6]], [[0], [2], [1], [5], [3, 4, 7], [6]], [[0, 2], [1], [5], [3, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch440.1

theorem checked441 : fastSearch 0 12 [0, 2, 1, 3, 5, 7, 6, 4] = out441 :=
  of_decide_eq_true checkedBatch440.2.1

theorem checked442 : fastSearch 0 12 [2, 0, 1, 3, 5, 7, 6, 4] = out442 :=
  of_decide_eq_true checkedBatch440.2.2.1

theorem checked443 : fastSearch 0 12 [0, 2, 5, 3, 1, 7, 6, 4] = out443 :=
  of_decide_eq_true checkedBatch440.2.2.2.1

theorem checked444 : fastSearch 0 12 [2, 0, 5, 3, 1, 7, 6, 4] = out444 :=
  of_decide_eq_true checkedBatch440.2.2.2.2

def out446 : List Schedule := []

def out447 : List Schedule := []

def out448 : List Schedule := []

def out449 : List Schedule := []

private theorem checkedBatch445 :
    (decide (fastNext 0 [0, 2, 1, 3, 5, 4, 6, 7] = [[[0], [2], [1, 3, 5], [4], [6], [7]],
      [[0, 2], [1, 3, 5], [4], [6], [7]],
      [[0], [2], [1, 3], [5], [4, 6], [7]],
      [[0], [2], [1], [3, 5], [4, 6], [7]],
      [[0], [2], [1, 3], [5], [4], [6, 7]],
      [[0], [2], [1], [3, 5], [4], [6, 7]],
      [[0], [2], [1], [3], [5], [4, 6, 7]],
      [[0, 2], [1], [3], [5], [4, 6, 7]],
      [[0], [2], [1, 3, 5], [4, 6, 7]],
      [[0, 2], [1, 3, 5], [4, 6, 7]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 3, 4, 1, 2, 6, 7] = out446) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 3, 1, 4, 6, 2, 7] = out447) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 5, 4, 1, 6, 2, 7] = out448) = true) ∧
    (decide (fastSearch 0 10 [5, 3, 0, 4, 1, 6, 2, 7] = out449) = true) := by decide +kernel

theorem next445 : fastNext 0 [0, 2, 1, 3, 5, 4, 6, 7] = [[[0], [2], [1, 3, 5], [4], [6], [7]], [[0, 2], [1, 3, 5], [4], [6], [7]], [[0], [2], [1, 3], [5], [4, 6], [7]], [[0], [2], [1], [3, 5], [4, 6], [7]], [[0], [2], [1, 3], [5], [4], [6, 7]], [[0], [2], [1], [3, 5], [4], [6, 7]], [[0], [2], [1], [3], [5], [4, 6, 7]], [[0, 2], [1], [3], [5], [4, 6, 7]], [[0], [2], [1, 3, 5], [4, 6, 7]], [[0, 2], [1, 3, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch445.1

theorem checked446 : fastSearch 0 10 [0, 5, 3, 4, 1, 2, 6, 7] = out446 :=
  of_decide_eq_true checkedBatch445.2.1

theorem checked447 : fastSearch 0 10 [0, 5, 3, 1, 4, 6, 2, 7] = out447 :=
  of_decide_eq_true checkedBatch445.2.2.1

theorem checked448 : fastSearch 0 10 [0, 3, 5, 4, 1, 6, 2, 7] = out448 :=
  of_decide_eq_true checkedBatch445.2.2.2.1

theorem checked449 : fastSearch 0 10 [5, 3, 0, 4, 1, 6, 2, 7] = out449 :=
  of_decide_eq_true checkedBatch445.2.2.2.2

def out450 : List Schedule := []

def out451 : List Schedule := []

def out452 : List Schedule := []

def out453 : List Schedule := []

def out454 : List Schedule := []

private theorem checkedBatch450 :
    (decide (fastSearch 0 10 [0, 5, 3, 1, 4, 2, 7, 6] = out450) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 5, 4, 1, 2, 7, 6] = out451) = true) ∧
    (decide (fastSearch 0 10 [5, 3, 0, 4, 1, 2, 7, 6] = out452) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 5, 1, 4, 7, 6, 2] = out453) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 5, 1, 4, 7, 6, 2] = out454) = true) := by decide +kernel

theorem checked450 : fastSearch 0 10 [0, 5, 3, 1, 4, 2, 7, 6] = out450 :=
  of_decide_eq_true checkedBatch450.1

theorem checked451 : fastSearch 0 10 [0, 3, 5, 4, 1, 2, 7, 6] = out451 :=
  of_decide_eq_true checkedBatch450.2.1

theorem checked452 : fastSearch 0 10 [5, 3, 0, 4, 1, 2, 7, 6] = out452 :=
  of_decide_eq_true checkedBatch450.2.2.1

theorem checked453 : fastSearch 0 10 [0, 3, 5, 1, 4, 7, 6, 2] = out453 :=
  of_decide_eq_true checkedBatch450.2.2.2.1

theorem checked454 : fastSearch 0 10 [3, 0, 5, 1, 4, 7, 6, 2] = out454 :=
  of_decide_eq_true checkedBatch450.2.2.2.2

def out455 : List Schedule := []

def out456 : List Schedule := []

def out457 : List Schedule := []

def out459 : List Schedule := []

private theorem checkedBatch455 :
    (decide (fastSearch 0 10 [5, 3, 0, 1, 4, 7, 6, 2] = out455) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 3, 4, 1, 7, 6, 2] = out456) = true) ∧
    (decide (fastSearch 0 10 [5, 3, 0, 4, 1, 7, 6, 2] = out457) = true) ∧
    (decide (fastNext 0 [0, 3, 5, 1, 4, 2, 6, 7] = [[[0], [3, 5], [1, 4], [2], [6], [7]],
      [[0], [3, 5], [1], [4], [2, 6], [7]],
      [[0], [3], [5], [1, 4], [2, 6], [7]],
      [[0, 3, 5], [1, 4], [2, 6], [7]],
      [[0], [3, 5], [1], [4], [2], [6, 7]],
      [[0], [3], [5], [1, 4], [2], [6, 7]],
      [[0, 3, 5], [1, 4], [2], [6, 7]],
      [[0], [3], [5], [1], [4], [2, 6, 7]],
      [[0, 3], [5], [1], [4], [2, 6, 7]],
      [[0, 3, 5], [1], [4], [2, 6, 7]],
      [[0], [3, 5], [1, 4], [2, 6, 7]],
      [[0, 3, 5], [1, 4], [2, 6, 7]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 3, 2, 1, 6, 4, 7] = out459) = true) := by decide +kernel

theorem checked455 : fastSearch 0 10 [5, 3, 0, 1, 4, 7, 6, 2] = out455 :=
  of_decide_eq_true checkedBatch455.1

theorem checked456 : fastSearch 0 10 [0, 5, 3, 4, 1, 7, 6, 2] = out456 :=
  of_decide_eq_true checkedBatch455.2.1

theorem checked457 : fastSearch 0 10 [5, 3, 0, 4, 1, 7, 6, 2] = out457 :=
  of_decide_eq_true checkedBatch455.2.2.1

theorem next458 : fastNext 0 [0, 3, 5, 1, 4, 2, 6, 7] = [[[0], [3, 5], [1, 4], [2], [6], [7]], [[0], [3, 5], [1], [4], [2, 6], [7]], [[0], [3], [5], [1, 4], [2, 6], [7]], [[0, 3, 5], [1, 4], [2, 6], [7]], [[0], [3, 5], [1], [4], [2], [6, 7]], [[0], [3], [5], [1, 4], [2], [6, 7]], [[0, 3, 5], [1, 4], [2], [6, 7]], [[0], [3], [5], [1], [4], [2, 6, 7]], [[0, 3], [5], [1], [4], [2, 6, 7]], [[0, 3, 5], [1], [4], [2, 6, 7]], [[0], [3, 5], [1, 4], [2, 6, 7]], [[0, 3, 5], [1, 4], [2, 6, 7]]] :=
  of_decide_eq_true checkedBatch455.2.2.2.1

theorem checked459 : fastSearch 0 10 [0, 5, 3, 2, 1, 6, 4, 7] = out459 :=
  of_decide_eq_true checkedBatch455.2.2.2.2

end MarkedDeterminantCoverage0
