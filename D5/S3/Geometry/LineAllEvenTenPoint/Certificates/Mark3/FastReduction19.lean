/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction19
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction19.checked380
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out380 : List Schedule := [[[[2], [5], [0, 3, 7], [1], [6], [4]], [[2], [5, 7], [3], [0], [1, 6], [4]], [[2, 7], [5], [3], [0, 6], [1], [4]], [[7], [2], [5], [3, 6], [0, 1, 4]], [[7], [2, 5, 6], [3], [4], [1], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [5], [0, 3, 7], [1], [6], [4]], [[2], [5], [7], [3], [0, 1, 6], [4]], [[2, 5, 7], [3, 6], [1], [0], [4]], [[7], [5], [2, 6], [3], [1], [0, 4]], [[7], [5, 6], [2], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

def out381 : List Schedule := []

def out383 : List Schedule := [[[[2], [0, 5], [3], [7], [4], [1, 6]], [[2], [5], [0, 3, 7], [4], [6], [1]], [[2, 5], [7], [3], [0, 4], [6], [1]], [[5], [2, 7], [3], [4], [0, 6], [1]], [[5, 7], [2, 3, 4, 6], [0], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]]]

private theorem checkedBatch380 :
    (decide (fastSearch 3 9 [2, 5, 0, 3, 7, 1, 6, 4] = out380) = true) ∧
    (decide (fastSearch 3 9 [5, 2, 3, 0, 7, 1, 6, 4] = out381) = true) ∧
    (decide (fastNext 3 [2, 5, 0, 3, 1, 7, 4, 6] = [[[2, 5], [0], [3], [1, 7], [4], [6]],
      [[2, 5], [0], [3], [1], [7], [4, 6]],
      [[2], [5], [0], [3], [1, 7], [4, 6]],
      [[2, 5], [0, 3], [1, 7], [4, 6]]]) = true) ∧
    (decide (fastSearch 3 10 [2, 0, 5, 3, 7, 4, 1, 6] = out383) = true) ∧
    (decide (fastNext 3 [2, 0, 5, 3, 1, 4, 7, 6] = [[[2], [0, 5], [3], [1, 4], [7], [6]],
      [[2], [0, 5], [3], [1], [4, 7], [6]],
      [[2], [0], [5], [3], [1, 4, 7], [6]]]) = true) := by decide +kernel

theorem checked380 : fastSearch 3 9 [2, 5, 0, 3, 7, 1, 6, 4] = out380 :=
  of_decide_eq_true checkedBatch380.1

theorem checked381 : fastSearch 3 9 [5, 2, 3, 0, 7, 1, 6, 4] = out381 :=
  of_decide_eq_true checkedBatch380.2.1

theorem next382 : fastNext 3 [2, 5, 0, 3, 1, 7, 4, 6] = [[[2, 5], [0], [3], [1, 7], [4], [6]], [[2, 5], [0], [3], [1], [7], [4, 6]], [[2], [5], [0], [3], [1, 7], [4, 6]], [[2, 5], [0, 3], [1, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch380.2.2.1

theorem checked383 : fastSearch 3 10 [2, 0, 5, 3, 7, 4, 1, 6] = out383 :=
  of_decide_eq_true checkedBatch380.2.2.2.1

theorem next384 : fastNext 3 [2, 0, 5, 3, 1, 4, 7, 6] = [[[2], [0, 5], [3], [1, 4], [7], [6]], [[2], [0, 5], [3], [1], [4, 7], [6]], [[2], [0], [5], [3], [1, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch380.2.2.2.2

def out385 : List Schedule := []

def out386 : List Schedule := [[[[0], [5], [2, 3, 7], [4], [1], [6]], [[0], [5], [7], [3], [2, 4], [1, 6]], [[0, 5, 7], [3, 4], [2], [6], [1]], [[7], [5], [0, 4], [3], [2, 6], [1]], [[7], [5], [4], [0, 3, 6], [2], [1]], [[7], [5], [4, 6], [3], [0, 2], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]]]

def out387 : List Schedule := []

def out389 : List Schedule := []

private theorem checkedBatch385 :
    (decide (fastSearch 3 10 [5, 0, 2, 3, 1, 7, 4, 6] = out385) = true) ∧
    (decide (fastSearch 3 10 [0, 5, 2, 3, 7, 4, 1, 6] = out386) = true) ∧
    (decide (fastSearch 3 10 [0, 5, 3, 2, 7, 4, 1, 6] = out387) = true) ∧
    (decide (fastNext 3 [0, 5, 2, 3, 1, 4, 7, 6] = [[[0, 5], [2], [3], [1, 4], [7], [6]],
      [[0, 5], [2], [3], [1], [4, 7], [6]],
      [[0], [5], [2], [3], [1, 4, 7], [6]],
      [[0], [5], [2, 3], [1, 4, 7], [6]]]) = true) ∧
    (decide (fastSearch 3 10 [5, 2, 0, 3, 4, 1, 7, 6] = out389) = true) := by decide +kernel

theorem checked385 : fastSearch 3 10 [5, 0, 2, 3, 1, 7, 4, 6] = out385 :=
  of_decide_eq_true checkedBatch385.1

theorem checked386 : fastSearch 3 10 [0, 5, 2, 3, 7, 4, 1, 6] = out386 :=
  of_decide_eq_true checkedBatch385.2.1

theorem checked387 : fastSearch 3 10 [0, 5, 3, 2, 7, 4, 1, 6] = out387 :=
  of_decide_eq_true checkedBatch385.2.2.1

theorem next388 : fastNext 3 [0, 5, 2, 3, 1, 4, 7, 6] = [[[0, 5], [2], [3], [1, 4], [7], [6]], [[0, 5], [2], [3], [1], [4, 7], [6]], [[0], [5], [2], [3], [1, 4, 7], [6]], [[0], [5], [2, 3], [1, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch385.2.2.2.1

theorem checked389 : fastSearch 3 10 [5, 2, 0, 3, 4, 1, 7, 6] = out389 :=
  of_decide_eq_true checkedBatch385.2.2.2.2

def out390 : List Schedule := []

def out391 : List Schedule := []

def out392 : List Schedule := [[[[0], [5], [2, 3, 4, 7], [1, 6]], [[0, 5, 7], [4], [3], [2], [6], [1]], [[7], [5], [0, 4], [3], [2, 6], [1]], [[7], [5], [4], [0, 3, 6], [2], [1]], [[7], [5], [4, 6], [3], [0, 2], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]], [[[0, 5], [2, 3, 4, 7], [1, 6]], [[5], [0, 7], [4], [3], [2, 6], [1]], [[5, 7], [0, 4], [3], [6], [2], [1]], [[7], [5], [4], [0, 3, 6], [2], [1]], [[7], [5], [4, 6], [3], [0, 2], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]]]

def out394 : List Schedule := []

private theorem checkedBatch390 :
    (decide (fastSearch 3 10 [5, 2, 0, 4, 3, 1, 7, 6] = out390) = true) ∧
    (decide (fastSearch 3 10 [2, 0, 5, 3, 4, 7, 1, 6] = out391) = true) ∧
    (decide (fastSearch 3 10 [0, 5, 2, 3, 4, 7, 1, 6] = out392) = true) ∧
    (decide (fastNext 3 [0, 2, 5, 3, 4, 1, 7, 6] = [[[0, 2, 5], [3], [4], [1], [7], [6]],
      [[0, 2, 5], [3, 4], [1], [7], [6]],
      [[0, 2], [5], [3], [4], [1, 7], [6]],
      [[0], [2, 5], [3], [4], [1, 7], [6]]]) = true) ∧
    (decide (fastSearch 3 11 [5, 2, 0, 3, 4, 1, 7, 6] = out394) = true) := by decide +kernel

theorem checked390 : fastSearch 3 10 [5, 2, 0, 4, 3, 1, 7, 6] = out390 :=
  of_decide_eq_true checkedBatch390.1

theorem checked391 : fastSearch 3 10 [2, 0, 5, 3, 4, 7, 1, 6] = out391 :=
  of_decide_eq_true checkedBatch390.2.1

theorem checked392 : fastSearch 3 10 [0, 5, 2, 3, 4, 7, 1, 6] = out392 :=
  of_decide_eq_true checkedBatch390.2.2.1

theorem next393 : fastNext 3 [0, 2, 5, 3, 4, 1, 7, 6] = [[[0, 2, 5], [3], [4], [1], [7], [6]], [[0, 2, 5], [3, 4], [1], [7], [6]], [[0, 2], [5], [3], [4], [1, 7], [6]], [[0], [2, 5], [3], [4], [1, 7], [6]]] :=
  of_decide_eq_true checkedBatch390.2.2.2.1

theorem checked394 : fastSearch 3 11 [5, 2, 0, 3, 4, 1, 7, 6] = out394 :=
  of_decide_eq_true checkedBatch390.2.2.2.2

def out395 : List Schedule := [[[[0, 2], [5], [3], [1, 7], [6], [4]], [[2], [0, 5], [3], [7], [1, 6], [4]], [[2], [5], [0, 3, 7], [6], [1], [4]], [[2], [5], [7], [3], [0, 6], [1, 4]], [[2, 5, 7], [3, 6], [0], [4], [1]], [[7], [5], [2, 6], [3], [0, 4], [1]], [[7], [5], [6], [2, 3, 4], [0], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]], [[[0, 2], [5], [3], [1, 7], [6], [4]], [[2], [0, 5], [3], [7], [1, 6], [4]], [[2], [5], [0, 3, 7], [6], [1], [4]], [[2], [5], [7], [3], [0, 6], [1, 4]], [[2, 5, 7], [3, 6], [0], [4], [1]], [[7], [5], [2, 6], [3], [0, 4], [1]], [[7], [5, 6], [2], [3], [4], [0, 1]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[0, 2], [5], [3], [1, 7], [6], [4]], [[2], [0, 5], [3], [7], [1, 6], [4]], [[2], [5], [0, 3, 7], [6], [1], [4]], [[2], [5], [7], [3], [0, 6], [1, 4]], [[2, 5, 7], [3, 6], [0], [4], [1]], [[7], [5], [2, 6], [3], [0, 4], [1]], [[7], [5, 6], [2, 3, 4], [0, 1]]]]

def out396 : List Schedule := []

def out397 : List Schedule := []

def out399 : List Schedule := []

private theorem checkedBatch395 :
    (decide (fastSearch 3 11 [0, 2, 5, 3, 1, 7, 6, 4] = out395) = true) ∧
    (decide (fastSearch 3 11 [5, 2, 0, 3, 1, 7, 6, 4] = out396) = true) ∧
    (decide (fastSearch 3 11 [5, 2, 0, 3, 7, 6, 4, 1] = out397) = true) ∧
    (decide (fastNext 3 [0, 2, 5, 3, 1, 4, 6, 7] = [[[0, 2, 5], [3], [1], [4], [6], [7]],
      [[0, 2], [5], [3], [1, 4], [6], [7]],
      [[0], [2, 5], [3], [1, 4], [6], [7]],
      [[0, 2], [5], [3], [1], [4, 6], [7]],
      [[0], [2, 5], [3], [1], [4, 6], [7]],
      [[0], [2], [5], [3], [1, 4, 6], [7]],
      [[0, 2, 5], [3], [1, 4, 6], [7]],
      [[0, 2], [5], [3], [1], [4], [6, 7]],
      [[0], [2, 5], [3], [1], [4], [6, 7]],
      [[0], [2], [5], [3], [1, 4], [6, 7]],
      [[0, 2, 5], [3], [1, 4], [6, 7]],
      [[0], [2], [5], [3], [1], [4, 6, 7]],
      [[0, 2, 5], [3], [1], [4, 6, 7]],
      [[0, 2, 5], [3], [1, 4, 6, 7]]]) = true) ∧
    (decide (fastSearch 3 11 [2, 6, 5, 3, 1, 0, 4, 7] = out399) = true) := by decide +kernel

theorem checked395 : fastSearch 3 11 [0, 2, 5, 3, 1, 7, 6, 4] = out395 :=
  of_decide_eq_true checkedBatch395.1

theorem checked396 : fastSearch 3 11 [5, 2, 0, 3, 1, 7, 6, 4] = out396 :=
  of_decide_eq_true checkedBatch395.2.1

theorem checked397 : fastSearch 3 11 [5, 2, 0, 3, 7, 6, 4, 1] = out397 :=
  of_decide_eq_true checkedBatch395.2.2.1

theorem next398 : fastNext 3 [0, 2, 5, 3, 1, 4, 6, 7] = [[[0, 2, 5], [3], [1], [4], [6], [7]], [[0, 2], [5], [3], [1, 4], [6], [7]], [[0], [2, 5], [3], [1, 4], [6], [7]], [[0, 2], [5], [3], [1], [4, 6], [7]], [[0], [2, 5], [3], [1], [4, 6], [7]], [[0], [2], [5], [3], [1, 4, 6], [7]], [[0, 2, 5], [3], [1, 4, 6], [7]], [[0, 2], [5], [3], [1], [4], [6, 7]], [[0], [2, 5], [3], [1], [4], [6, 7]], [[0], [2], [5], [3], [1, 4], [6, 7]], [[0, 2, 5], [3], [1, 4], [6, 7]], [[0], [2], [5], [3], [1], [4, 6, 7]], [[0, 2, 5], [3], [1], [4, 6, 7]], [[0, 2, 5], [3], [1, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch395.2.2.2.1

theorem checked399 : fastSearch 3 11 [2, 6, 5, 3, 1, 0, 4, 7] = out399 :=
  of_decide_eq_true checkedBatch395.2.2.2.2

end MarkedDeterminantCoverage3
