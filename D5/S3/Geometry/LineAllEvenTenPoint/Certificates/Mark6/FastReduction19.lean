/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction19
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction19.next380
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out381 : List Schedule := []

def out382 : List Schedule := []

def out383 : List Schedule := []

def out384 : List Schedule := []

private theorem checkedBatch380 :
    (decide (fastNext 6 [2, 0, 3, 1, 5, 4, 6, 7] = [[[2], [0, 3], [1, 5], [4], [6], [7]],
      [[2], [0], [3], [1], [5], [4, 6, 7]],
      [[2], [0, 3], [1, 5], [4, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 11 [2, 5, 1, 0, 3, 4, 6, 7] = out381) = true) ∧
    (decide (fastSearch 6 11 [2, 0, 5, 1, 4, 3, 6, 7] = out382) = true) ∧
    (decide (fastSearch 6 11 [2, 5, 1, 0, 3, 6, 4, 7] = out383) = true) ∧
    (decide (fastSearch 6 11 [2, 5, 1, 0, 6, 4, 3, 7] = out384) = true) := by decide +kernel

theorem next380 : fastNext 6 [2, 0, 3, 1, 5, 4, 6, 7] = [[[2], [0, 3], [1, 5], [4], [6], [7]], [[2], [0], [3], [1], [5], [4, 6, 7]], [[2], [0, 3], [1, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch380.1

theorem checked381 : fastSearch 6 11 [2, 5, 1, 0, 3, 4, 6, 7] = out381 :=
  of_decide_eq_true checkedBatch380.2.1

theorem checked382 : fastSearch 6 11 [2, 0, 5, 1, 4, 3, 6, 7] = out382 :=
  of_decide_eq_true checkedBatch380.2.2.1

theorem checked383 : fastSearch 6 11 [2, 5, 1, 0, 3, 6, 4, 7] = out383 :=
  of_decide_eq_true checkedBatch380.2.2.2.1

theorem checked384 : fastSearch 6 11 [2, 5, 1, 0, 6, 4, 3, 7] = out384 :=
  of_decide_eq_true checkedBatch380.2.2.2.2

def out385 : List Schedule := []

def out386 : List Schedule := []

def out387 : List Schedule := []

def out388 : List Schedule := []

def out389 : List Schedule := []

private theorem checkedBatch385 :
    (decide (fastSearch 6 11 [2, 5, 1, 0, 3, 4, 7, 6] = out385) = true) ∧
    (decide (fastSearch 6 11 [2, 0, 1, 5, 3, 7, 6, 4] = out386) = true) ∧
    (decide (fastSearch 6 11 [2, 5, 1, 0, 3, 7, 6, 4] = out387) = true) ∧
    (decide (fastSearch 6 11 [2, 0, 5, 1, 7, 6, 4, 3] = out388) = true) ∧
    (decide (fastSearch 6 11 [2, 5, 1, 0, 7, 6, 4, 3] = out389) = true) := by decide +kernel

theorem checked385 : fastSearch 6 11 [2, 5, 1, 0, 3, 4, 7, 6] = out385 :=
  of_decide_eq_true checkedBatch385.1

theorem checked386 : fastSearch 6 11 [2, 0, 1, 5, 3, 7, 6, 4] = out386 :=
  of_decide_eq_true checkedBatch385.2.1

theorem checked387 : fastSearch 6 11 [2, 5, 1, 0, 3, 7, 6, 4] = out387 :=
  of_decide_eq_true checkedBatch385.2.2.1

theorem checked388 : fastSearch 6 11 [2, 0, 5, 1, 7, 6, 4, 3] = out388 :=
  of_decide_eq_true checkedBatch385.2.2.2.1

theorem checked389 : fastSearch 6 11 [2, 5, 1, 0, 7, 6, 4, 3] = out389 :=
  of_decide_eq_true checkedBatch385.2.2.2.2

def out391 : List Schedule := []

def out392 : List Schedule := []

def out393 : List Schedule := []

def out394 : List Schedule := []

private theorem checkedBatch390 :
    (decide (fastNext 6 [2, 0, 1, 5, 3, 4, 6, 7] = [[[2], [0, 1, 5], [3], [4], [6], [7]],
      [[2], [0, 1], [5], [3, 4], [6], [7]],
      [[2], [0], [1, 5], [3, 4], [6], [7]],
      [[2], [0, 1, 5], [3], [4, 6], [7]],
      [[2], [0, 1, 5], [3, 4, 6], [7]],
      [[2], [0, 1, 5], [3], [4], [6, 7]],
      [[2], [0], [1], [5], [3], [4, 6, 7]],
      [[2], [0, 1, 5], [3], [4, 6, 7]],
      [[2], [0, 1], [5], [3, 4, 6, 7]],
      [[2], [0], [1, 5], [3, 4, 6, 7]],
      [[2], [0, 1, 5], [3, 4, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 11 [5, 2, 0, 3, 1, 4, 6, 7] = out391) = true) ∧
    (decide (fastSearch 6 11 [2, 0, 5, 3, 4, 1, 6, 7] = out392) = true) ∧
    (decide (fastSearch 6 11 [0, 5, 2, 3, 4, 1, 6, 7] = out393) = true) ∧
    (decide (fastSearch 6 11 [5, 2, 0, 3, 1, 6, 4, 7] = out394) = true) := by decide +kernel

theorem next390 : fastNext 6 [2, 0, 1, 5, 3, 4, 6, 7] = [[[2], [0, 1, 5], [3], [4], [6], [7]], [[2], [0, 1], [5], [3, 4], [6], [7]], [[2], [0], [1, 5], [3, 4], [6], [7]], [[2], [0, 1, 5], [3], [4, 6], [7]], [[2], [0, 1, 5], [3, 4, 6], [7]], [[2], [0, 1, 5], [3], [4], [6, 7]], [[2], [0], [1], [5], [3], [4, 6, 7]], [[2], [0, 1, 5], [3], [4, 6, 7]], [[2], [0, 1], [5], [3, 4, 6, 7]], [[2], [0], [1, 5], [3, 4, 6, 7]], [[2], [0, 1, 5], [3, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch390.1

theorem checked391 : fastSearch 6 11 [5, 2, 0, 3, 1, 4, 6, 7] = out391 :=
  of_decide_eq_true checkedBatch390.2.1

theorem checked392 : fastSearch 6 11 [2, 0, 5, 3, 4, 1, 6, 7] = out392 :=
  of_decide_eq_true checkedBatch390.2.2.1

theorem checked393 : fastSearch 6 11 [0, 5, 2, 3, 4, 1, 6, 7] = out393 :=
  of_decide_eq_true checkedBatch390.2.2.2.1

theorem checked394 : fastSearch 6 11 [5, 2, 0, 3, 1, 6, 4, 7] = out394 :=
  of_decide_eq_true checkedBatch390.2.2.2.2

def out395 : List Schedule := []

def out396 : List Schedule := []

def out397 : List Schedule := []

def out398 : List Schedule := []

def out399 : List Schedule := []

private theorem checkedBatch395 :
    (decide (fastSearch 6 11 [5, 2, 0, 3, 6, 4, 1, 7] = out395) = true) ∧
    (decide (fastSearch 6 11 [5, 2, 0, 3, 1, 4, 7, 6] = out396) = true) ∧
    (decide (fastSearch 6 11 [0, 2, 5, 3, 1, 7, 6, 4] = out397) = true) ∧
    (decide (fastSearch 6 11 [5, 2, 0, 3, 1, 7, 6, 4] = out398) = true) ∧
    (decide (fastSearch 6 11 [2, 0, 5, 3, 7, 6, 4, 1] = out399) = true) := by decide +kernel

theorem checked395 : fastSearch 6 11 [5, 2, 0, 3, 6, 4, 1, 7] = out395 :=
  of_decide_eq_true checkedBatch395.1

theorem checked396 : fastSearch 6 11 [5, 2, 0, 3, 1, 4, 7, 6] = out396 :=
  of_decide_eq_true checkedBatch395.2.1

theorem checked397 : fastSearch 6 11 [0, 2, 5, 3, 1, 7, 6, 4] = out397 :=
  of_decide_eq_true checkedBatch395.2.2.1

theorem checked398 : fastSearch 6 11 [5, 2, 0, 3, 1, 7, 6, 4] = out398 :=
  of_decide_eq_true checkedBatch395.2.2.2.1

theorem checked399 : fastSearch 6 11 [2, 0, 5, 3, 7, 6, 4, 1] = out399 :=
  of_decide_eq_true checkedBatch395.2.2.2.2

end MarkedDeterminantCoverage6
