/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction19
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction19.checked380
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out380 : List Schedule := []

def out381 : List Schedule := []

def out382 : List Schedule := []

def out383 : List Schedule := []

def out384 : List Schedule := []

private theorem checkedBatch380 :
    (decide (fastSearch 5 11 [6, 2, 1, 0, 5, 3, 7, 4] = out380) = true) ∧
    (decide (fastSearch 5 11 [2, 1, 0, 6, 3, 7, 5, 4] = out381) = true) ∧
    (decide (fastSearch 5 11 [0, 6, 2, 1, 3, 7, 5, 4] = out382) = true) ∧
    (decide (fastSearch 5 11 [6, 2, 1, 0, 3, 7, 5, 4] = out383) = true) ∧
    (decide (fastSearch 5 11 [0, 1, 2, 6, 7, 5, 3, 4] = out384) = true) := by decide +kernel

theorem checked380 : fastSearch 5 11 [6, 2, 1, 0, 5, 3, 7, 4] = out380 :=
  of_decide_eq_true checkedBatch380.1

theorem checked381 : fastSearch 5 11 [2, 1, 0, 6, 3, 7, 5, 4] = out381 :=
  of_decide_eq_true checkedBatch380.2.1

theorem checked382 : fastSearch 5 11 [0, 6, 2, 1, 3, 7, 5, 4] = out382 :=
  of_decide_eq_true checkedBatch380.2.2.1

theorem checked383 : fastSearch 5 11 [6, 2, 1, 0, 3, 7, 5, 4] = out383 :=
  of_decide_eq_true checkedBatch380.2.2.2.1

theorem checked384 : fastSearch 5 11 [0, 1, 2, 6, 7, 5, 3, 4] = out384 :=
  of_decide_eq_true checkedBatch380.2.2.2.2

def out385 : List Schedule := []

def out386 : List Schedule := []

def out387 : List Schedule := []

def out388 : List Schedule := []

private theorem checkedBatch385 :
    (decide (fastSearch 5 11 [2, 1, 0, 6, 7, 5, 3, 4] = out385) = true) ∧
    (decide (fastSearch 5 11 [1, 0, 6, 2, 7, 5, 3, 4] = out386) = true) ∧
    (decide (fastSearch 5 11 [0, 6, 2, 1, 7, 5, 3, 4] = out387) = true) ∧
    (decide (fastSearch 5 11 [6, 2, 1, 0, 7, 5, 3, 4] = out388) = true) ∧
    (decide (fastNext 5 [0, 1, 2, 6, 3, 5, 7, 4] = [[[0, 1, 2], [6], [3], [5], [7], [4]],
      [[0, 1], [2, 6], [3], [5], [7], [4]],
      [[0], [1, 2, 6], [3], [5], [7], [4]],
      [[0, 1, 2], [6], [3, 5], [7], [4]],
      [[0], [1, 2, 6], [3, 5], [7], [4]],
      [[0, 1, 2, 6], [3, 5], [7], [4]],
      [[0, 1, 2], [6], [3], [5, 7], [4]],
      [[0], [1, 2, 6], [3], [5, 7], [4]],
      [[0, 1, 2, 6], [3], [5, 7], [4]],
      [[0], [1], [2], [6], [3, 5, 7], [4]],
      [[0, 1, 2], [6], [3, 5, 7], [4]],
      [[0, 1], [2, 6], [3, 5, 7], [4]],
      [[0], [1, 2, 6], [3, 5, 7], [4]],
      [[0, 1, 2, 6], [3, 5, 7], [4]]]) = true) := by decide +kernel

theorem checked385 : fastSearch 5 11 [2, 1, 0, 6, 7, 5, 3, 4] = out385 :=
  of_decide_eq_true checkedBatch385.1

theorem checked386 : fastSearch 5 11 [1, 0, 6, 2, 7, 5, 3, 4] = out386 :=
  of_decide_eq_true checkedBatch385.2.1

theorem checked387 : fastSearch 5 11 [0, 6, 2, 1, 7, 5, 3, 4] = out387 :=
  of_decide_eq_true checkedBatch385.2.2.1

theorem checked388 : fastSearch 5 11 [6, 2, 1, 0, 7, 5, 3, 4] = out388 :=
  of_decide_eq_true checkedBatch385.2.2.2.1

theorem next389 : fastNext 5 [0, 1, 2, 6, 3, 5, 7, 4] = [[[0, 1, 2], [6], [3], [5], [7], [4]], [[0, 1], [2, 6], [3], [5], [7], [4]], [[0], [1, 2, 6], [3], [5], [7], [4]], [[0, 1, 2], [6], [3, 5], [7], [4]], [[0], [1, 2, 6], [3, 5], [7], [4]], [[0, 1, 2, 6], [3, 5], [7], [4]], [[0, 1, 2], [6], [3], [5, 7], [4]], [[0], [1, 2, 6], [3], [5, 7], [4]], [[0, 1, 2, 6], [3], [5, 7], [4]], [[0], [1], [2], [6], [3, 5, 7], [4]], [[0, 1, 2], [6], [3, 5, 7], [4]], [[0, 1], [2, 6], [3, 5, 7], [4]], [[0], [1, 2, 6], [3, 5, 7], [4]], [[0, 1, 2, 6], [3, 5, 7], [4]]] :=
  of_decide_eq_true checkedBatch385.2.2.2.2

def out390 : List Schedule := []

def out391 : List Schedule := []

def out393 : List Schedule := []

def out394 : List Schedule := []

private theorem checkedBatch390 :
    (decide (fastSearch 5 12 [2, 1, 0, 6, 3, 5, 7, 4] = out390) = true) ∧
    (decide (fastSearch 5 12 [1, 0, 6, 3, 2, 5, 7, 4] = out391) = true) ∧
    (decide (fastNext 5 [0, 1, 2, 3, 6, 5, 4, 7] = [[[0, 1, 2], [3], [6], [5], [4], [7]],
      [[0, 1], [2, 3], [6], [5], [4], [7]],
      [[0], [1, 2, 3], [6], [5], [4], [7]],
      [[0, 1], [2], [3, 6], [5], [4], [7]],
      [[0], [1, 2], [3, 6], [5], [4], [7]],
      [[0], [1], [2, 3, 6], [5], [4], [7]],
      [[0, 1, 2, 3, 6], [5], [4], [7]],
      [[0, 1], [2], [3], [6], [5], [4, 7]],
      [[0], [1, 2], [3], [6], [5], [4, 7]],
      [[0], [1], [2, 3], [6], [5], [4, 7]],
      [[0], [1], [2], [3, 6], [5], [4, 7]],
      [[0, 1, 2], [3, 6], [5], [4, 7]],
      [[0, 1], [2, 3, 6], [5], [4, 7]]]) = true) ∧
    (decide (fastSearch 5 13 [2, 1, 0, 3, 6, 5, 4, 7] = out393) = true) ∧
    (decide (fastSearch 5 12 [1, 3, 0, 6, 2, 5, 4, 7] = out394) = true) := by decide +kernel

theorem checked390 : fastSearch 5 12 [2, 1, 0, 6, 3, 5, 7, 4] = out390 :=
  of_decide_eq_true checkedBatch390.1

theorem checked391 : fastSearch 5 12 [1, 0, 6, 3, 2, 5, 7, 4] = out391 :=
  of_decide_eq_true checkedBatch390.2.1

theorem next392 : fastNext 5 [0, 1, 2, 3, 6, 5, 4, 7] = [[[0, 1, 2], [3], [6], [5], [4], [7]], [[0, 1], [2, 3], [6], [5], [4], [7]], [[0], [1, 2, 3], [6], [5], [4], [7]], [[0, 1], [2], [3, 6], [5], [4], [7]], [[0], [1, 2], [3, 6], [5], [4], [7]], [[0], [1], [2, 3, 6], [5], [4], [7]], [[0, 1, 2, 3, 6], [5], [4], [7]], [[0, 1], [2], [3], [6], [5], [4, 7]], [[0], [1, 2], [3], [6], [5], [4, 7]], [[0], [1], [2, 3], [6], [5], [4, 7]], [[0], [1], [2], [3, 6], [5], [4, 7]], [[0, 1, 2], [3, 6], [5], [4, 7]], [[0, 1], [2, 3, 6], [5], [4, 7]]] :=
  of_decide_eq_true checkedBatch390.2.2.1

theorem checked393 : fastSearch 5 13 [2, 1, 0, 3, 6, 5, 4, 7] = out393 :=
  of_decide_eq_true checkedBatch390.2.2.2.1

theorem checked394 : fastSearch 5 12 [1, 3, 0, 6, 2, 5, 4, 7] = out394 :=
  of_decide_eq_true checkedBatch390.2.2.2.2

def out395 : List Schedule := []

def out396 : List Schedule := []

def out398 : List Schedule := []

def out399 : List Schedule := []

private theorem checkedBatch395 :
    (decide (fastSearch 5 12 [1, 3, 0, 2, 6, 5, 7, 4] = out395) = true) ∧
    (decide (fastSearch 5 12 [1, 0, 3, 6, 2, 5, 7, 4] = out396) = true) ∧
    (decide (fastNext 5 [1, 0, 3, 2, 6, 5, 4, 7] = [[[1], [0, 3], [2, 6], [5], [4], [7]],
      [[1], [0, 3], [2], [6], [5], [4, 7]],
      [[1], [0], [3], [2, 6], [5], [4, 7]]]) = true) ∧
    (decide (fastSearch 5 13 [0, 3, 2, 1, 6, 5, 4, 7] = out398) = true) ∧
    (decide (fastSearch 5 13 [3, 2, 1, 0, 6, 5, 4, 7] = out399) = true) := by decide +kernel

theorem checked395 : fastSearch 5 12 [1, 3, 0, 2, 6, 5, 7, 4] = out395 :=
  of_decide_eq_true checkedBatch395.1

theorem checked396 : fastSearch 5 12 [1, 0, 3, 6, 2, 5, 7, 4] = out396 :=
  of_decide_eq_true checkedBatch395.2.1

theorem next397 : fastNext 5 [1, 0, 3, 2, 6, 5, 4, 7] = [[[1], [0, 3], [2, 6], [5], [4], [7]], [[1], [0, 3], [2], [6], [5], [4, 7]], [[1], [0], [3], [2, 6], [5], [4, 7]]] :=
  of_decide_eq_true checkedBatch395.2.2.1

theorem checked398 : fastSearch 5 13 [0, 3, 2, 1, 6, 5, 4, 7] = out398 :=
  of_decide_eq_true checkedBatch395.2.2.2.1

theorem checked399 : fastSearch 5 13 [3, 2, 1, 0, 6, 5, 4, 7] = out399 :=
  of_decide_eq_true checkedBatch395.2.2.2.2

end MarkedDeterminantCoverage5
