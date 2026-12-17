/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction19
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction19.checked380
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out380 : List Schedule := []

def out382 : List Schedule := []

def out383 : List Schedule := []

def out384 : List Schedule := []

private theorem checkedBatch380 :
    (decide (fastSearch 2 11 [2, 1, 6, 0, 3, 7, 5, 4] = out380) = true) ∧
    (decide (fastNext 2 [2, 1, 0, 6, 3, 5, 7, 4] = [[[2], [1], [0, 6], [3, 5], [7], [4]],
      [[2], [1], [0, 6], [3], [5, 7], [4]],
      [[2], [1], [0], [6], [3, 5, 7], [4]]]) = true) ∧
    (decide (fastSearch 2 12 [1, 0, 6, 3, 2, 5, 7, 4] = out382) = true) ∧
    (decide (fastSearch 2 12 [0, 6, 3, 2, 1, 5, 7, 4] = out383) = true) ∧
    (decide (fastSearch 2 12 [6, 3, 2, 1, 0, 5, 7, 4] = out384) = true) := by decide +kernel

theorem checked380 : fastSearch 2 11 [2, 1, 6, 0, 3, 7, 5, 4] = out380 :=
  of_decide_eq_true checkedBatch380.1

theorem next381 : fastNext 2 [2, 1, 0, 6, 3, 5, 7, 4] = [[[2], [1], [0, 6], [3, 5], [7], [4]], [[2], [1], [0, 6], [3], [5, 7], [4]], [[2], [1], [0], [6], [3, 5, 7], [4]]] :=
  of_decide_eq_true checkedBatch380.2.1

theorem checked382 : fastSearch 2 12 [1, 0, 6, 3, 2, 5, 7, 4] = out382 :=
  of_decide_eq_true checkedBatch380.2.2.1

theorem checked383 : fastSearch 2 12 [0, 6, 3, 2, 1, 5, 7, 4] = out383 :=
  of_decide_eq_true checkedBatch380.2.2.2.1

theorem checked384 : fastSearch 2 12 [6, 3, 2, 1, 0, 5, 7, 4] = out384 :=
  of_decide_eq_true checkedBatch380.2.2.2.2

def out386 : List Schedule := []

def out387 : List Schedule := []

def out388 : List Schedule := []

def out389 : List Schedule := []

private theorem checkedBatch385 :
    (decide (fastNext 2 [0, 1, 2, 3, 6, 5, 4, 7] = [[[0], [1, 2, 3], [6], [5], [4], [7]],
      [[0, 1], [2], [3, 6], [5], [4], [7]],
      [[0, 1, 2, 3, 6], [5], [4], [7]],
      [[0, 1], [2], [3], [6], [5], [4, 7]],
      [[0, 1, 2, 3], [6], [5], [4, 7]],
      [[0], [1], [2], [3, 6], [5], [4, 7]],
      [[0, 1, 2], [3, 6], [5], [4, 7]],
      [[0, 1], [2, 3, 6], [5], [4, 7]],
      [[0], [1, 2, 3, 6], [5], [4, 7]],
      [[0, 1, 2, 3, 6], [5], [4, 7]]]) = true) ∧
    (decide (fastSearch 2 12 [0, 2, 6, 3, 1, 5, 4, 7] = out386) = true) ∧
    (decide (fastSearch 2 11 [2, 6, 0, 3, 5, 1, 4, 7] = out387) = true) ∧
    (decide (fastSearch 2 11 [2, 6, 0, 3, 1, 5, 7, 4] = out388) = true) ∧
    (decide (fastSearch 2 11 [2, 0, 6, 3, 5, 1, 7, 4] = out389) = true) := by decide +kernel

theorem next385 : fastNext 2 [0, 1, 2, 3, 6, 5, 4, 7] = [[[0], [1, 2, 3], [6], [5], [4], [7]], [[0, 1], [2], [3, 6], [5], [4], [7]], [[0, 1, 2, 3, 6], [5], [4], [7]], [[0, 1], [2], [3], [6], [5], [4, 7]], [[0, 1, 2, 3], [6], [5], [4, 7]], [[0], [1], [2], [3, 6], [5], [4, 7]], [[0, 1, 2], [3, 6], [5], [4, 7]], [[0, 1], [2, 3, 6], [5], [4, 7]], [[0], [1, 2, 3, 6], [5], [4, 7]], [[0, 1, 2, 3, 6], [5], [4, 7]]] :=
  of_decide_eq_true checkedBatch385.1

theorem checked386 : fastSearch 2 12 [0, 2, 6, 3, 1, 5, 4, 7] = out386 :=
  of_decide_eq_true checkedBatch385.2.1

theorem checked387 : fastSearch 2 11 [2, 6, 0, 3, 5, 1, 4, 7] = out387 :=
  of_decide_eq_true checkedBatch385.2.2.1

theorem checked388 : fastSearch 2 11 [2, 6, 0, 3, 1, 5, 7, 4] = out388 :=
  of_decide_eq_true checkedBatch385.2.2.2.1

theorem checked389 : fastSearch 2 11 [2, 0, 6, 3, 5, 1, 7, 4] = out389 :=
  of_decide_eq_true checkedBatch385.2.2.2.2

def out391 : List Schedule := []

def out392 : List Schedule := []

def out393 : List Schedule := []

def out394 : List Schedule := []

private theorem checkedBatch390 :
    (decide (fastNext 2 [2, 0, 6, 3, 1, 5, 4, 7] = [[[2], [0, 6], [3], [1, 5], [4], [7]],
      [[2], [0, 6], [3], [1], [5], [4, 7]],
      [[2], [0], [6], [3], [1, 5], [4, 7]]]) = true) ∧
    (decide (fastSearch 2 12 [0, 2, 3, 1, 6, 5, 7, 4] = out391) = true) ∧
    (decide (fastSearch 2 11 [0, 2, 6, 1, 5, 3, 7, 4] = out392) = true) ∧
    (decide (fastSearch 2 11 [0, 2, 6, 1, 3, 7, 5, 4] = out393) = true) ∧
    (decide (fastSearch 2 11 [2, 0, 1, 6, 7, 5, 3, 4] = out394) = true) := by decide +kernel

theorem next390 : fastNext 2 [2, 0, 6, 3, 1, 5, 4, 7] = [[[2], [0, 6], [3], [1, 5], [4], [7]], [[2], [0, 6], [3], [1], [5], [4, 7]], [[2], [0], [6], [3], [1, 5], [4, 7]]] :=
  of_decide_eq_true checkedBatch390.1

theorem checked391 : fastSearch 2 12 [0, 2, 3, 1, 6, 5, 7, 4] = out391 :=
  of_decide_eq_true checkedBatch390.2.1

theorem checked392 : fastSearch 2 11 [0, 2, 6, 1, 5, 3, 7, 4] = out392 :=
  of_decide_eq_true checkedBatch390.2.2.1

theorem checked393 : fastSearch 2 11 [0, 2, 6, 1, 3, 7, 5, 4] = out393 :=
  of_decide_eq_true checkedBatch390.2.2.2.1

theorem checked394 : fastSearch 2 11 [2, 0, 1, 6, 7, 5, 3, 4] = out394 :=
  of_decide_eq_true checkedBatch390.2.2.2.2

def out397 : List Schedule := []

def out398 : List Schedule := []

private theorem checkedBatch395 :
    (decide (fastNext 2 [0, 2, 1, 6, 3, 5, 7, 4] = [[[0], [2], [1, 6], [3, 5], [7], [4]],
      [[0], [2], [1, 6], [3], [5, 7], [4]],
      [[0], [2], [1], [6], [3, 5, 7], [4]],
      [[0, 2], [1], [6], [3, 5, 7], [4]]]) = true) ∧
    (decide (fastNext 2 [0, 2, 1, 3, 6, 5, 4, 7] = [[[0], [2], [1, 3, 6], [5], [4], [7]],
      [[0, 2], [1, 3, 6], [5], [4], [7]],
      [[0], [2], [1, 3], [6], [5], [4, 7]],
      [[0], [2], [1], [3, 6], [5], [4, 7]]]) = true) ∧
    (decide (fastSearch 2 12 [2, 1, 6, 3, 0, 5, 4, 7] = out397) = true) ∧
    (decide (fastSearch 2 12 [2, 1, 3, 0, 6, 5, 7, 4] = out398) = true) ∧
    (decide (fastNext 2 [2, 1, 0, 3, 6, 5, 4, 7] = [[[2], [1], [0, 3, 6], [5], [4], [7]],
      [[2], [1], [0, 3], [6], [5], [4, 7]],
      [[2], [1], [0], [3, 6], [5], [4, 7]]]) = true) := by decide +kernel

theorem next395 : fastNext 2 [0, 2, 1, 6, 3, 5, 7, 4] = [[[0], [2], [1, 6], [3, 5], [7], [4]], [[0], [2], [1, 6], [3], [5, 7], [4]], [[0], [2], [1], [6], [3, 5, 7], [4]], [[0, 2], [1], [6], [3, 5, 7], [4]]] :=
  of_decide_eq_true checkedBatch395.1

theorem next396 : fastNext 2 [0, 2, 1, 3, 6, 5, 4, 7] = [[[0], [2], [1, 3, 6], [5], [4], [7]], [[0, 2], [1, 3, 6], [5], [4], [7]], [[0], [2], [1, 3], [6], [5], [4, 7]], [[0], [2], [1], [3, 6], [5], [4, 7]]] :=
  of_decide_eq_true checkedBatch395.2.1

theorem checked397 : fastSearch 2 12 [2, 1, 6, 3, 0, 5, 4, 7] = out397 :=
  of_decide_eq_true checkedBatch395.2.2.1

theorem checked398 : fastSearch 2 12 [2, 1, 3, 0, 6, 5, 7, 4] = out398 :=
  of_decide_eq_true checkedBatch395.2.2.2.1

theorem next399 : fastNext 2 [2, 1, 0, 3, 6, 5, 4, 7] = [[[2], [1], [0, 3, 6], [5], [4], [7]], [[2], [1], [0, 3], [6], [5], [4, 7]], [[2], [1], [0], [3, 6], [5], [4, 7]]] :=
  of_decide_eq_true checkedBatch395.2.2.2.2

end MarkedDeterminantCoverage2
