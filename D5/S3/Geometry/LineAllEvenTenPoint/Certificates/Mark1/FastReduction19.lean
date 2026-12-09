/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction19
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction19.next380
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out381 : List Schedule := []

def out382 : List Schedule := []

def out383 : List Schedule := []

def out384 : List Schedule := []

private theorem checkedBatch380 :
    (decide (fastNext 1 [1, 4, 0, 6, 7, 2, 3, 5] = [[[1], [4], [0, 6, 7], [2], [3], [5]],
      [[1, 4], [0, 6, 7], [2], [3], [5]],
      [[1], [4], [0, 6], [7], [2, 3], [5]],
      [[1], [4], [0], [6, 7], [2, 3], [5]],
      [[1], [4], [0, 6], [7], [2], [3, 5]],
      [[1], [4], [0], [6, 7], [2], [3, 5]],
      [[1], [4], [0], [6], [7], [2, 3, 5]],
      [[1, 4], [0], [6], [7], [2, 3, 5]],
      [[1], [4], [0, 6, 7], [2, 3, 5]],
      [[1, 4], [0, 6, 7], [2, 3, 5]]]) = true) ∧
    (decide (fastSearch 1 10 [1, 0, 6, 4, 7, 2, 3, 5] = out381) = true) ∧
    (decide (fastSearch 1 10 [1, 0, 6, 4, 2, 7, 5, 3] = out382) = true) ∧
    (decide (fastSearch 1 10 [1, 0, 4, 6, 7, 2, 5, 3] = out383) = true) ∧
    (decide (fastSearch 1 10 [1, 6, 4, 0, 7, 2, 5, 3] = out384) = true) := by decide +kernel

theorem next380 : fastNext 1 [1, 4, 0, 6, 7, 2, 3, 5] = [[[1], [4], [0, 6, 7], [2], [3], [5]], [[1, 4], [0, 6, 7], [2], [3], [5]], [[1], [4], [0, 6], [7], [2, 3], [5]], [[1], [4], [0], [6, 7], [2, 3], [5]], [[1], [4], [0, 6], [7], [2], [3, 5]], [[1], [4], [0], [6, 7], [2], [3, 5]], [[1], [4], [0], [6], [7], [2, 3, 5]], [[1, 4], [0], [6], [7], [2, 3, 5]], [[1], [4], [0, 6, 7], [2, 3, 5]], [[1, 4], [0, 6, 7], [2, 3, 5]]] :=
  of_decide_eq_true checkedBatch380.1

theorem checked381 : fastSearch 1 10 [1, 0, 6, 4, 7, 2, 3, 5] = out381 :=
  of_decide_eq_true checkedBatch380.2.1

theorem checked382 : fastSearch 1 10 [1, 0, 6, 4, 2, 7, 5, 3] = out382 :=
  of_decide_eq_true checkedBatch380.2.2.1

theorem checked383 : fastSearch 1 10 [1, 0, 4, 6, 7, 2, 5, 3] = out383 :=
  of_decide_eq_true checkedBatch380.2.2.2.1

theorem checked384 : fastSearch 1 10 [1, 6, 4, 0, 7, 2, 5, 3] = out384 :=
  of_decide_eq_true checkedBatch380.2.2.2.2

def out387 : List Schedule := []

def out388 : List Schedule := []

private theorem checkedBatch385 :
    (decide (fastNext 1 [1, 0, 4, 6, 2, 7, 3, 5] = [[[1], [0, 4, 6], [2], [7], [3], [5]],
      [[1], [0, 4], [6], [2, 7], [3], [5]],
      [[1], [0], [4, 6], [2, 7], [3], [5]],
      [[1], [0, 4], [6], [2], [7], [3, 5]],
      [[1], [0], [4, 6], [2], [7], [3, 5]],
      [[1], [0], [4], [6], [2, 7], [3, 5]],
      [[1], [0, 4, 6], [2, 7], [3, 5]]]) = true) ∧
    (decide (fastNext 1 [1, 0, 4, 2, 6, 3, 7, 5] = [[[1], [0, 4], [2, 6], [3], [7], [5]],
      [[1], [0, 4], [2], [6], [3, 7], [5]],
      [[1], [0], [4], [2, 6], [3, 7], [5]]]) = true) ∧
    (decide (fastSearch 1 12 [0, 4, 2, 1, 6, 3, 7, 5] = out387) = true) ∧
    (decide (fastSearch 1 12 [4, 2, 1, 0, 6, 3, 7, 5] = out388) = true) ∧
    (decide (fastNext 1 [0, 1, 2, 4, 3, 6, 5, 7] = [[[0, 1, 2], [4], [3], [6], [5], [7]],
      [[0], [1], [2, 4], [3, 6], [5], [7]],
      [[0, 1, 2, 4], [3, 6], [5], [7]],
      [[0], [1], [2, 4], [3], [6], [5, 7]],
      [[0, 1, 2, 4], [3], [6], [5, 7]],
      [[0], [1], [2], [4], [3, 6], [5, 7]],
      [[0, 1, 2], [4], [3, 6], [5, 7]],
      [[0, 1], [2, 4], [3, 6], [5, 7]],
      [[0], [1, 2, 4], [3, 6], [5, 7]],
      [[0, 1, 2, 4], [3, 6], [5, 7]]]) = true) := by decide +kernel

theorem next385 : fastNext 1 [1, 0, 4, 6, 2, 7, 3, 5] = [[[1], [0, 4, 6], [2], [7], [3], [5]], [[1], [0, 4], [6], [2, 7], [3], [5]], [[1], [0], [4, 6], [2, 7], [3], [5]], [[1], [0, 4], [6], [2], [7], [3, 5]], [[1], [0], [4, 6], [2], [7], [3, 5]], [[1], [0], [4], [6], [2, 7], [3, 5]], [[1], [0, 4, 6], [2, 7], [3, 5]]] :=
  of_decide_eq_true checkedBatch385.1

theorem next386 : fastNext 1 [1, 0, 4, 2, 6, 3, 7, 5] = [[[1], [0, 4], [2, 6], [3], [7], [5]], [[1], [0, 4], [2], [6], [3, 7], [5]], [[1], [0], [4], [2, 6], [3, 7], [5]]] :=
  of_decide_eq_true checkedBatch385.2.1

theorem checked387 : fastSearch 1 12 [0, 4, 2, 1, 6, 3, 7, 5] = out387 :=
  of_decide_eq_true checkedBatch385.2.2.1

theorem checked388 : fastSearch 1 12 [4, 2, 1, 0, 6, 3, 7, 5] = out388 :=
  of_decide_eq_true checkedBatch385.2.2.2.1

theorem next389 : fastNext 1 [0, 1, 2, 4, 3, 6, 5, 7] = [[[0, 1, 2], [4], [3], [6], [5], [7]], [[0], [1], [2, 4], [3, 6], [5], [7]], [[0, 1, 2, 4], [3, 6], [5], [7]], [[0], [1], [2, 4], [3], [6], [5, 7]], [[0, 1, 2, 4], [3], [6], [5, 7]], [[0], [1], [2], [4], [3, 6], [5, 7]], [[0, 1, 2], [4], [3, 6], [5, 7]], [[0, 1], [2, 4], [3, 6], [5, 7]], [[0], [1, 2, 4], [3, 6], [5, 7]], [[0, 1, 2, 4], [3, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch385.2.2.2.2

def out390 : List Schedule := []

def out391 : List Schedule := []

def out392 : List Schedule := []

def out393 : List Schedule := []

def out394 : List Schedule := []

private theorem checkedBatch390 :
    (decide (fastSearch 1 13 [2, 1, 0, 4, 3, 6, 5, 7] = out390) = true) ∧
    (decide (fastSearch 1 13 [0, 4, 3, 2, 1, 6, 5, 7] = out391) = true) ∧
    (decide (fastSearch 1 13 [4, 3, 2, 1, 0, 6, 5, 7] = out392) = true) ∧
    (decide (fastSearch 1 12 [0, 1, 6, 3, 2, 5, 4, 7] = out393) = true) ∧
    (decide (fastSearch 1 11 [1, 6, 0, 3, 5, 2, 4, 7] = out394) = true) := by decide +kernel

theorem checked390 : fastSearch 1 13 [2, 1, 0, 4, 3, 6, 5, 7] = out390 :=
  of_decide_eq_true checkedBatch390.1

theorem checked391 : fastSearch 1 13 [0, 4, 3, 2, 1, 6, 5, 7] = out391 :=
  of_decide_eq_true checkedBatch390.2.1

theorem checked392 : fastSearch 1 13 [4, 3, 2, 1, 0, 6, 5, 7] = out392 :=
  of_decide_eq_true checkedBatch390.2.2.1

theorem checked393 : fastSearch 1 12 [0, 1, 6, 3, 2, 5, 4, 7] = out393 :=
  of_decide_eq_true checkedBatch390.2.2.2.1

theorem checked394 : fastSearch 1 11 [1, 6, 0, 3, 5, 2, 4, 7] = out394 :=
  of_decide_eq_true checkedBatch390.2.2.2.2

def out395 : List Schedule := []

def out396 : List Schedule := []

def out398 : List Schedule := []

def out399 : List Schedule := []

private theorem checkedBatch395 :
    (decide (fastSearch 1 11 [1, 6, 0, 3, 2, 5, 7, 4] = out395) = true) ∧
    (decide (fastSearch 1 11 [1, 0, 6, 3, 5, 2, 7, 4] = out396) = true) ∧
    (decide (fastNext 1 [1, 0, 6, 3, 2, 5, 4, 7] = [[[1], [0, 6], [3], [2, 5], [4], [7]],
      [[1], [0, 6], [3], [2], [5], [4, 7]],
      [[1], [0], [6], [3], [2, 5], [4, 7]]]) = true) ∧
    (decide (fastSearch 1 12 [6, 3, 2, 1, 0, 5, 4, 7] = out398) = true) ∧
    (decide (fastSearch 1 12 [0, 1, 3, 2, 6, 5, 7, 4] = out399) = true) := by decide +kernel

theorem checked395 : fastSearch 1 11 [1, 6, 0, 3, 2, 5, 7, 4] = out395 :=
  of_decide_eq_true checkedBatch395.1

theorem checked396 : fastSearch 1 11 [1, 0, 6, 3, 5, 2, 7, 4] = out396 :=
  of_decide_eq_true checkedBatch395.2.1

theorem next397 : fastNext 1 [1, 0, 6, 3, 2, 5, 4, 7] = [[[1], [0, 6], [3], [2, 5], [4], [7]], [[1], [0, 6], [3], [2], [5], [4, 7]], [[1], [0], [6], [3], [2, 5], [4, 7]]] :=
  of_decide_eq_true checkedBatch395.2.2.1

theorem checked398 : fastSearch 1 12 [6, 3, 2, 1, 0, 5, 4, 7] = out398 :=
  of_decide_eq_true checkedBatch395.2.2.2.1

theorem checked399 : fastSearch 1 12 [0, 1, 3, 2, 6, 5, 7, 4] = out399 :=
  of_decide_eq_true checkedBatch395.2.2.2.2

end MarkedDeterminantCoverage1
