/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction19
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction19.checked380
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out380 : List Schedule := []

def out381 : List Schedule := []

def out382 : List Schedule := []

def out383 : List Schedule := []

def out384 : List Schedule := []

private theorem checkedBatch380 :
    (decide (fastSearch 7 10 [1, 4, 5, 2, 0, 6, 7, 3] = out380) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 2, 0, 6, 5, 7, 3] = out381) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 0, 6, 5, 2, 7, 3] = out382) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 6, 5, 2, 0, 7, 3] = out383) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 6, 5, 2, 0, 7, 3] = out384) = true) := by decide +kernel

theorem checked380 : fastSearch 7 10 [1, 4, 5, 2, 0, 6, 7, 3] = out380 :=
  of_decide_eq_true checkedBatch380.1

theorem checked381 : fastSearch 7 10 [4, 1, 2, 0, 6, 5, 7, 3] = out381 :=
  of_decide_eq_true checkedBatch380.2.1

theorem checked382 : fastSearch 7 10 [1, 4, 0, 6, 5, 2, 7, 3] = out382 :=
  of_decide_eq_true checkedBatch380.2.2.1

theorem checked383 : fastSearch 7 10 [1, 4, 6, 5, 2, 0, 7, 3] = out383 :=
  of_decide_eq_true checkedBatch380.2.2.2.1

theorem checked384 : fastSearch 7 10 [4, 1, 6, 5, 2, 0, 7, 3] = out384 :=
  of_decide_eq_true checkedBatch380.2.2.2.2

def out386 : List Schedule := []

def out387 : List Schedule := []

def out388 : List Schedule := []

def out389 : List Schedule := []

private theorem checkedBatch385 :
    (decide (fastNext 7 [1, 4, 0, 2, 5, 6, 3, 7] = [[[1, 4], [0, 2], [5], [6], [3], [7]],
      [[1, 4], [0], [2, 5], [6], [3], [7]],
      [[1], [4], [0, 2, 5], [6], [3], [7]],
      [[1, 4], [0], [2], [5, 6], [3], [7]],
      [[1], [4], [0, 2], [5, 6], [3], [7]],
      [[1], [4], [0], [2, 5, 6], [3], [7]],
      [[1], [4], [0, 2, 5], [6], [3, 7]],
      [[1, 4], [0, 2], [5, 6], [3, 7]],
      [[1], [4], [0], [2, 5, 6], [3, 7]],
      [[1], [4], [0, 2, 5, 6], [3, 7]],
      [[1, 4], [0, 2, 5, 6], [3, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 4, 0, 2, 6, 3, 7] = out386) = true) ∧
    (decide (fastSearch 7 9 [4, 1, 0, 6, 5, 2, 3, 7] = out387) = true) ∧
    (decide (fastSearch 7 9 [1, 4, 6, 5, 0, 2, 3, 7] = out388) = true) ∧
    (decide (fastSearch 7 9 [4, 1, 0, 5, 6, 3, 2, 7] = out389) = true) := by decide +kernel

theorem next385 : fastNext 7 [1, 4, 0, 2, 5, 6, 3, 7] = [[[1, 4], [0, 2], [5], [6], [3], [7]], [[1, 4], [0], [2, 5], [6], [3], [7]], [[1], [4], [0, 2, 5], [6], [3], [7]], [[1, 4], [0], [2], [5, 6], [3], [7]], [[1], [4], [0, 2], [5, 6], [3], [7]], [[1], [4], [0], [2, 5, 6], [3], [7]], [[1], [4], [0, 2, 5], [6], [3, 7]], [[1, 4], [0, 2], [5, 6], [3, 7]], [[1], [4], [0], [2, 5, 6], [3, 7]], [[1], [4], [0, 2, 5, 6], [3, 7]], [[1, 4], [0, 2, 5, 6], [3, 7]]] :=
  of_decide_eq_true checkedBatch385.1

theorem checked386 : fastSearch 7 10 [1, 5, 4, 0, 2, 6, 3, 7] = out386 :=
  of_decide_eq_true checkedBatch385.2.1

theorem checked387 : fastSearch 7 9 [4, 1, 0, 6, 5, 2, 3, 7] = out387 :=
  of_decide_eq_true checkedBatch385.2.2.1

theorem checked388 : fastSearch 7 9 [1, 4, 6, 5, 0, 2, 3, 7] = out388 :=
  of_decide_eq_true checkedBatch385.2.2.2.1

theorem checked389 : fastSearch 7 9 [4, 1, 0, 5, 6, 3, 2, 7] = out389 :=
  of_decide_eq_true checkedBatch385.2.2.2.2

def out390 : List Schedule := []

def out391 : List Schedule := []

def out392 : List Schedule := []

def out393 : List Schedule := []

def out394 : List Schedule := []

private theorem checkedBatch390 :
    (decide (fastSearch 7 9 [1, 4, 5, 0, 6, 3, 2, 7] = out390) = true) ∧
    (decide (fastSearch 7 9 [1, 4, 0, 6, 5, 3, 2, 7] = out391) = true) ∧
    (decide (fastSearch 7 9 [4, 1, 6, 5, 0, 3, 2, 7] = out392) = true) ∧
    (decide (fastSearch 7 9 [1, 4, 6, 5, 0, 2, 7, 3] = out393) = true) ∧
    (decide (fastSearch 7 9 [4, 1, 5, 0, 6, 7, 3, 2] = out394) = true) := by decide +kernel

theorem checked390 : fastSearch 7 9 [1, 4, 5, 0, 6, 3, 2, 7] = out390 :=
  of_decide_eq_true checkedBatch390.1

theorem checked391 : fastSearch 7 9 [1, 4, 0, 6, 5, 3, 2, 7] = out391 :=
  of_decide_eq_true checkedBatch390.2.1

theorem checked392 : fastSearch 7 9 [4, 1, 6, 5, 0, 3, 2, 7] = out392 :=
  of_decide_eq_true checkedBatch390.2.2.1

theorem checked393 : fastSearch 7 9 [1, 4, 6, 5, 0, 2, 7, 3] = out393 :=
  of_decide_eq_true checkedBatch390.2.2.2.1

theorem checked394 : fastSearch 7 9 [4, 1, 5, 0, 6, 7, 3, 2] = out394 :=
  of_decide_eq_true checkedBatch390.2.2.2.2

def out395 : List Schedule := []

def out396 : List Schedule := []

def out397 : List Schedule := []

def out399 : List Schedule := []

private theorem checkedBatch395 :
    (decide (fastSearch 7 9 [4, 1, 0, 6, 5, 7, 3, 2] = out395) = true) ∧
    (decide (fastSearch 7 9 [1, 4, 6, 5, 0, 7, 3, 2] = out396) = true) ∧
    (decide (fastSearch 7 9 [4, 1, 6, 5, 0, 7, 3, 2] = out397) = true) ∧
    (decide (fastNext 7 [1, 4, 0, 5, 6, 2, 3, 7] = [[[1, 4], [0, 5], [6], [2], [3], [7]],
      [[1, 4], [0], [5, 6], [2], [3], [7]],
      [[1], [4], [0, 5, 6], [2], [3], [7]],
      [[1, 4], [0], [5], [6], [2, 3], [7]],
      [[1], [4], [0, 5], [6], [2, 3], [7]],
      [[1], [4], [0], [5, 6], [2, 3], [7]],
      [[1, 4], [0, 5, 6], [2, 3], [7]],
      [[1], [4], [0, 5, 6], [2], [3, 7]],
      [[1, 4], [0, 5], [6], [2, 3, 7]],
      [[1, 4], [0], [5, 6], [2, 3, 7]],
      [[1], [4], [0, 5, 6], [2, 3, 7]],
      [[1, 4], [0, 5, 6], [2, 3, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [1, 0, 5, 4, 6, 2, 3, 7] = out399) = true) := by decide +kernel

theorem checked395 : fastSearch 7 9 [4, 1, 0, 6, 5, 7, 3, 2] = out395 :=
  of_decide_eq_true checkedBatch395.1

theorem checked396 : fastSearch 7 9 [1, 4, 6, 5, 0, 7, 3, 2] = out396 :=
  of_decide_eq_true checkedBatch395.2.1

theorem checked397 : fastSearch 7 9 [4, 1, 6, 5, 0, 7, 3, 2] = out397 :=
  of_decide_eq_true checkedBatch395.2.2.1

theorem next398 : fastNext 7 [1, 4, 0, 5, 6, 2, 3, 7] = [[[1, 4], [0, 5], [6], [2], [3], [7]], [[1, 4], [0], [5, 6], [2], [3], [7]], [[1], [4], [0, 5, 6], [2], [3], [7]], [[1, 4], [0], [5], [6], [2, 3], [7]], [[1], [4], [0, 5], [6], [2, 3], [7]], [[1], [4], [0], [5, 6], [2, 3], [7]], [[1, 4], [0, 5, 6], [2, 3], [7]], [[1], [4], [0, 5, 6], [2], [3, 7]], [[1, 4], [0, 5], [6], [2, 3, 7]], [[1, 4], [0], [5, 6], [2, 3, 7]], [[1], [4], [0, 5, 6], [2, 3, 7]], [[1, 4], [0, 5, 6], [2, 3, 7]]] :=
  of_decide_eq_true checkedBatch395.2.2.2.1

theorem checked399 : fastSearch 7 10 [1, 0, 5, 4, 6, 2, 3, 7] = out399 :=
  of_decide_eq_true checkedBatch395.2.2.2.2

end MarkedDeterminantCoverage7
