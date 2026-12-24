/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction19
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction19.checked380
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out380 : List Schedule := []

def out381 : List Schedule := []

def out382 : List Schedule := []

def out383 : List Schedule := []

def out384 : List Schedule := []

private theorem checkedBatch380 :
    (decide (fastSearch 0 9 [2, 0, 5, 7, 6, 1, 3, 4] = out380) = true) ∧
    (decide (fastSearch 0 9 [5, 2, 0, 7, 6, 1, 3, 4] = out381) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 2, 1, 6, 7, 4, 3] = out382) = true) ∧
    (decide (fastSearch 0 9 [0, 2, 5, 6, 1, 7, 4, 3] = out383) = true) ∧
    (decide (fastSearch 0 9 [5, 2, 0, 6, 1, 7, 4, 3] = out384) = true) := by decide +kernel

theorem checked380 : fastSearch 0 9 [2, 0, 5, 7, 6, 1, 3, 4] = out380 :=
  of_decide_eq_true checkedBatch380.1

theorem checked381 : fastSearch 0 9 [5, 2, 0, 7, 6, 1, 3, 4] = out381 :=
  of_decide_eq_true checkedBatch380.2.1

theorem checked382 : fastSearch 0 9 [0, 5, 2, 1, 6, 7, 4, 3] = out382 :=
  of_decide_eq_true checkedBatch380.2.2.1

theorem checked383 : fastSearch 0 9 [0, 2, 5, 6, 1, 7, 4, 3] = out383 :=
  of_decide_eq_true checkedBatch380.2.2.2.1

theorem checked384 : fastSearch 0 9 [5, 2, 0, 6, 1, 7, 4, 3] = out384 :=
  of_decide_eq_true checkedBatch380.2.2.2.2

def out385 : List Schedule := []

def out386 : List Schedule := []

def out387 : List Schedule := []

def out388 : List Schedule := []

private theorem checkedBatch385 :
    (decide (fastSearch 0 9 [0, 2, 5, 1, 7, 6, 4, 3] = out385) = true) ∧
    (decide (fastSearch 0 9 [5, 2, 0, 1, 7, 6, 4, 3] = out386) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 2, 7, 6, 1, 4, 3] = out387) = true) ∧
    (decide (fastSearch 0 9 [5, 2, 0, 7, 6, 1, 4, 3] = out388) = true) ∧
    (decide (fastNext 0 [0, 2, 5, 1, 6, 7, 3, 4] = [[[0], [2, 5], [1, 6], [7], [3], [4]],
      [[0], [2, 5], [1], [6, 7], [3], [4]],
      [[0], [2], [5], [1, 6, 7], [3], [4]],
      [[0, 2], [5], [1, 6, 7], [3], [4]],
      [[0, 2, 5], [1, 6, 7], [3], [4]],
      [[0], [2, 5], [1], [6], [7], [3, 4]],
      [[0], [2], [5], [1, 6], [7], [3, 4]],
      [[0, 2, 5], [1, 6], [7], [3, 4]],
      [[0], [2], [5], [1], [6, 7], [3, 4]],
      [[0, 2, 5], [1], [6, 7], [3, 4]],
      [[0], [2, 5], [1, 6, 7], [3, 4]],
      [[0, 2, 5], [1, 6, 7], [3, 4]]]) = true) := by decide +kernel

theorem checked385 : fastSearch 0 9 [0, 2, 5, 1, 7, 6, 4, 3] = out385 :=
  of_decide_eq_true checkedBatch385.1

theorem checked386 : fastSearch 0 9 [5, 2, 0, 1, 7, 6, 4, 3] = out386 :=
  of_decide_eq_true checkedBatch385.2.1

theorem checked387 : fastSearch 0 9 [0, 5, 2, 7, 6, 1, 4, 3] = out387 :=
  of_decide_eq_true checkedBatch385.2.2.1

theorem checked388 : fastSearch 0 9 [5, 2, 0, 7, 6, 1, 4, 3] = out388 :=
  of_decide_eq_true checkedBatch385.2.2.2.1

theorem next389 : fastNext 0 [0, 2, 5, 1, 6, 7, 3, 4] = [[[0], [2, 5], [1, 6], [7], [3], [4]], [[0], [2, 5], [1], [6, 7], [3], [4]], [[0], [2], [5], [1, 6, 7], [3], [4]], [[0, 2], [5], [1, 6, 7], [3], [4]], [[0, 2, 5], [1, 6, 7], [3], [4]], [[0], [2, 5], [1], [6], [7], [3, 4]], [[0], [2], [5], [1, 6], [7], [3, 4]], [[0, 2, 5], [1, 6], [7], [3, 4]], [[0], [2], [5], [1], [6, 7], [3, 4]], [[0, 2, 5], [1], [6, 7], [3, 4]], [[0], [2, 5], [1, 6, 7], [3, 4]], [[0, 2, 5], [1, 6, 7], [3, 4]]] :=
  of_decide_eq_true checkedBatch385.2.2.2.2

def out390 : List Schedule := []

def out392 : List Schedule := []

def out394 : List Schedule := []

private theorem checkedBatch390 :
    (decide (fastSearch 0 10 [0, 2, 1, 6, 5, 7, 3, 4] = out390) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 5, 6, 3, 7, 4] = [[[0], [2], [1, 5, 6], [3], [7], [4]],
      [[0, 2], [1, 5, 6], [3], [7], [4]],
      [[0], [2], [1, 5], [6], [3, 7], [4]],
      [[0], [2], [1], [5, 6], [3, 7], [4]]]) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 5, 1, 6, 3, 7, 4] = out392) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 5, 3, 6, 4, 7] = [[[0], [2], [1, 5], [3, 6], [4], [7]],
      [[0], [2], [1, 5], [3], [6], [4, 7]],
      [[0], [2], [1], [5], [3, 6], [4, 7]],
      [[0, 2], [1, 5], [3, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 5, 2, 4, 1, 7, 6] = out394) = true) := by decide +kernel

theorem checked390 : fastSearch 0 10 [0, 2, 1, 6, 5, 7, 3, 4] = out390 :=
  of_decide_eq_true checkedBatch390.1

theorem next391 : fastNext 0 [0, 2, 1, 5, 6, 3, 7, 4] = [[[0], [2], [1, 5, 6], [3], [7], [4]], [[0, 2], [1, 5, 6], [3], [7], [4]], [[0], [2], [1, 5], [6], [3, 7], [4]], [[0], [2], [1], [5, 6], [3, 7], [4]]] :=
  of_decide_eq_true checkedBatch390.2.1

theorem checked392 : fastSearch 0 11 [2, 0, 5, 1, 6, 3, 7, 4] = out392 :=
  of_decide_eq_true checkedBatch390.2.2.1

theorem next393 : fastNext 0 [0, 2, 1, 5, 3, 6, 4, 7] = [[[0], [2], [1, 5], [3, 6], [4], [7]], [[0], [2], [1, 5], [3], [6], [4, 7]], [[0], [2], [1], [5], [3, 6], [4, 7]], [[0, 2], [1, 5], [3, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch390.2.2.2.1

theorem checked394 : fastSearch 0 10 [0, 3, 5, 2, 4, 1, 7, 6] = out394 :=
  of_decide_eq_true checkedBatch390.2.2.2.2

def out395 : List Schedule := []

def out396 : List Schedule := []

def out397 : List Schedule := []

def out399 : List Schedule := []

private theorem checkedBatch395 :
    (decide (fastSearch 0 10 [0, 3, 5, 2, 1, 7, 4, 6] = out395) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 5, 7, 4, 1, 6] = out396) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 2, 5, 7, 4, 1, 6] = out397) = true) ∧
    (decide (fastNext 0 [0, 3, 2, 5, 1, 4, 7, 6] = [[[0], [3], [2, 5], [1, 4], [7], [6]],
      [[0], [3], [2, 5], [1], [4, 7], [6]],
      [[0], [3], [2], [5], [1, 4, 7], [6]],
      [[0, 3], [2], [5], [1, 4, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 2, 1, 5, 7, 4, 6] = out399) = true) := by decide +kernel

theorem checked395 : fastSearch 0 10 [0, 3, 5, 2, 1, 7, 4, 6] = out395 :=
  of_decide_eq_true checkedBatch395.1

theorem checked396 : fastSearch 0 10 [0, 3, 2, 5, 7, 4, 1, 6] = out396 :=
  of_decide_eq_true checkedBatch395.2.1

theorem checked397 : fastSearch 0 10 [3, 0, 2, 5, 7, 4, 1, 6] = out397 :=
  of_decide_eq_true checkedBatch395.2.2.1

theorem next398 : fastNext 0 [0, 3, 2, 5, 1, 4, 7, 6] = [[[0], [3], [2, 5], [1, 4], [7], [6]], [[0], [3], [2, 5], [1], [4, 7], [6]], [[0], [3], [2], [5], [1, 4, 7], [6]], [[0, 3], [2], [5], [1, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch395.2.2.2.1

theorem checked399 : fastSearch 0 11 [0, 3, 2, 1, 5, 7, 4, 6] = out399 :=
  of_decide_eq_true checkedBatch395.2.2.2.2

end MarkedDeterminantCoverage0
