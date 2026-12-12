/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction21
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction21.checked420
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out420 : List Schedule := []

def out421 : List Schedule := []

def out422 : List Schedule := []

def out423 : List Schedule := []

def out424 : List Schedule := []

private theorem checkedBatch420 :
    (decide (fastSearch 1 10 [1, 2, 6, 5, 0, 4, 3, 7] = out420) = true) ∧
    (decide (fastSearch 1 10 [6, 2, 1, 5, 0, 4, 3, 7] = out421) = true) ∧
    (decide (fastSearch 1 10 [1, 6, 2, 0, 5, 3, 7, 4] = out422) = true) ∧
    (decide (fastSearch 1 10 [1, 2, 6, 5, 0, 3, 7, 4] = out423) = true) ∧
    (decide (fastSearch 1 10 [6, 2, 1, 5, 0, 3, 7, 4] = out424) = true) := by decide +kernel

theorem checked420 : fastSearch 1 10 [1, 2, 6, 5, 0, 4, 3, 7] = out420 :=
  of_decide_eq_true checkedBatch420.1

theorem checked421 : fastSearch 1 10 [6, 2, 1, 5, 0, 4, 3, 7] = out421 :=
  of_decide_eq_true checkedBatch420.2.1

theorem checked422 : fastSearch 1 10 [1, 6, 2, 0, 5, 3, 7, 4] = out422 :=
  of_decide_eq_true checkedBatch420.2.2.1

theorem checked423 : fastSearch 1 10 [1, 2, 6, 5, 0, 3, 7, 4] = out423 :=
  of_decide_eq_true checkedBatch420.2.2.2.1

theorem checked424 : fastSearch 1 10 [6, 2, 1, 5, 0, 3, 7, 4] = out424 :=
  of_decide_eq_true checkedBatch420.2.2.2.2

def out425 : List Schedule := []

def out426 : List Schedule := []

def out427 : List Schedule := []

def out428 : List Schedule := []

def out429 : List Schedule := []

private theorem checkedBatch425 :
    (decide (fastSearch 1 10 [1, 2, 6, 0, 5, 7, 4, 3] = out425) = true) ∧
    (decide (fastSearch 1 10 [2, 1, 6, 0, 5, 7, 4, 3] = out426) = true) ∧
    (decide (fastSearch 1 10 [6, 2, 1, 0, 5, 7, 4, 3] = out427) = true) ∧
    (decide (fastSearch 1 10 [1, 6, 2, 5, 0, 7, 4, 3] = out428) = true) ∧
    (decide (fastSearch 1 10 [6, 2, 1, 5, 0, 7, 4, 3] = out429) = true) := by decide +kernel

theorem checked425 : fastSearch 1 10 [1, 2, 6, 0, 5, 7, 4, 3] = out425 :=
  of_decide_eq_true checkedBatch425.1

theorem checked426 : fastSearch 1 10 [2, 1, 6, 0, 5, 7, 4, 3] = out426 :=
  of_decide_eq_true checkedBatch425.2.1

theorem checked427 : fastSearch 1 10 [6, 2, 1, 0, 5, 7, 4, 3] = out427 :=
  of_decide_eq_true checkedBatch425.2.2.1

theorem checked428 : fastSearch 1 10 [1, 6, 2, 5, 0, 7, 4, 3] = out428 :=
  of_decide_eq_true checkedBatch425.2.2.2.1

theorem checked429 : fastSearch 1 10 [6, 2, 1, 5, 0, 7, 4, 3] = out429 :=
  of_decide_eq_true checkedBatch425.2.2.2.2

def out431 : List Schedule := []

def out432 : List Schedule := []

def out433 : List Schedule := []

private theorem checkedBatch430 :
    (decide (fastNext 1 [1, 2, 6, 0, 5, 3, 4, 7] = [[[1], [2, 6], [0, 5], [3], [4], [7]],
      [[1], [2, 6], [0], [5], [3, 4], [7]],
      [[1], [2], [6], [0, 5], [3, 4], [7]],
      [[1, 2, 6], [0, 5], [3, 4], [7]],
      [[1], [2, 6], [0], [5], [3], [4, 7]],
      [[1], [2], [6], [0, 5], [3], [4, 7]],
      [[1, 2, 6], [0, 5], [3], [4, 7]],
      [[1], [2], [6], [0], [5], [3, 4, 7]],
      [[1, 2], [6], [0], [5], [3, 4, 7]],
      [[1, 2, 6], [0], [5], [3, 4, 7]],
      [[1], [2, 6], [0, 5], [3, 4, 7]],
      [[1, 2, 6], [0, 5], [3, 4, 7]]]) = true) ∧
    (decide (fastSearch 1 11 [1, 2, 6, 0, 3, 5, 7, 4] = out431) = true) ∧
    (decide (fastSearch 1 11 [1, 2, 0, 6, 5, 3, 7, 4] = out432) = true) ∧
    (decide (fastSearch 1 11 [2, 1, 6, 0, 5, 3, 7, 4] = out433) = true) ∧
    (decide (fastNext 1 [1, 2, 0, 6, 3, 5, 4, 7] = [[[1], [2], [0, 6], [3, 5], [4], [7]],
      [[1], [2], [0, 6], [3], [5], [4, 7]],
      [[1], [2], [0], [6], [3, 5], [4, 7]],
      [[1, 2], [0, 6], [3, 5], [4, 7]]]) = true) := by decide +kernel

theorem next430 : fastNext 1 [1, 2, 6, 0, 5, 3, 4, 7] = [[[1], [2, 6], [0, 5], [3], [4], [7]], [[1], [2, 6], [0], [5], [3, 4], [7]], [[1], [2], [6], [0, 5], [3, 4], [7]], [[1, 2, 6], [0, 5], [3, 4], [7]], [[1], [2, 6], [0], [5], [3], [4, 7]], [[1], [2], [6], [0, 5], [3], [4, 7]], [[1, 2, 6], [0, 5], [3], [4, 7]], [[1], [2], [6], [0], [5], [3, 4, 7]], [[1, 2], [6], [0], [5], [3, 4, 7]], [[1, 2, 6], [0], [5], [3, 4, 7]], [[1], [2, 6], [0, 5], [3, 4, 7]], [[1, 2, 6], [0, 5], [3, 4, 7]]] :=
  of_decide_eq_true checkedBatch430.1

theorem checked431 : fastSearch 1 11 [1, 2, 6, 0, 3, 5, 7, 4] = out431 :=
  of_decide_eq_true checkedBatch430.2.1

theorem checked432 : fastSearch 1 11 [1, 2, 0, 6, 5, 3, 7, 4] = out432 :=
  of_decide_eq_true checkedBatch430.2.2.1

theorem checked433 : fastSearch 1 11 [2, 1, 6, 0, 5, 3, 7, 4] = out433 :=
  of_decide_eq_true checkedBatch430.2.2.2.1

theorem next434 : fastNext 1 [1, 2, 0, 6, 3, 5, 4, 7] = [[[1], [2], [0, 6], [3, 5], [4], [7]], [[1], [2], [0, 6], [3], [5], [4, 7]], [[1], [2], [0], [6], [3, 5], [4, 7]], [[1, 2], [0, 6], [3, 5], [4, 7]]] :=
  of_decide_eq_true checkedBatch430.2.2.2.2

def out435 : List Schedule := []

def out436 : List Schedule := []

def out437 : List Schedule := []

def out438 : List Schedule := []

private theorem checkedBatch435 :
    (decide (fastSearch 1 11 [1, 2, 6, 3, 0, 5, 7, 4] = out435) = true) ∧
    (decide (fastSearch 1 11 [2, 1, 6, 3, 0, 5, 7, 4] = out436) = true) ∧
    (decide (fastSearch 1 11 [1, 2, 3, 0, 6, 7, 5, 4] = out437) = true) ∧
    (decide (fastSearch 1 11 [1, 2, 0, 6, 3, 7, 5, 4] = out438) = true) ∧
    (decide (fastNext 1 [1, 2, 0, 3, 6, 5, 7, 4] = [[[1], [2], [0, 3, 6], [5], [7], [4]],
      [[1, 2], [0, 3, 6], [5], [7], [4]],
      [[1], [2], [0, 3], [6], [5, 7], [4]],
      [[1], [2], [0], [3, 6], [5, 7], [4]]]) = true) := by decide +kernel

theorem checked435 : fastSearch 1 11 [1, 2, 6, 3, 0, 5, 7, 4] = out435 :=
  of_decide_eq_true checkedBatch435.1

theorem checked436 : fastSearch 1 11 [2, 1, 6, 3, 0, 5, 7, 4] = out436 :=
  of_decide_eq_true checkedBatch435.2.1

theorem checked437 : fastSearch 1 11 [1, 2, 3, 0, 6, 7, 5, 4] = out437 :=
  of_decide_eq_true checkedBatch435.2.2.1

theorem checked438 : fastSearch 1 11 [1, 2, 0, 6, 3, 7, 5, 4] = out438 :=
  of_decide_eq_true checkedBatch435.2.2.2.1

theorem next439 : fastNext 1 [1, 2, 0, 3, 6, 5, 7, 4] = [[[1], [2], [0, 3, 6], [5], [7], [4]], [[1, 2], [0, 3, 6], [5], [7], [4]], [[1], [2], [0, 3], [6], [5, 7], [4]], [[1], [2], [0], [3, 6], [5, 7], [4]]] :=
  of_decide_eq_true checkedBatch435.2.2.2.2

end MarkedDeterminantCoverage1
