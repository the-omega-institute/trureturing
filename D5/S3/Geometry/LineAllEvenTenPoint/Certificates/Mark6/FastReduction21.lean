/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction21
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction21.checked420
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out420 : List Schedule := []

def out421 : List Schedule := []

def out422 : List Schedule := []

def out423 : List Schedule := []

def out424 : List Schedule := []

private theorem checkedBatch420 :
    (decide (fastSearch 6 11 [1, 0, 5, 3, 4, 2, 6, 7] = out420) = true) ∧
    (decide (fastSearch 6 11 [1, 5, 3, 0, 2, 6, 4, 7] = out421) = true) ∧
    (decide (fastSearch 6 11 [1, 5, 3, 0, 6, 4, 2, 7] = out422) = true) ∧
    (decide (fastSearch 6 11 [1, 5, 3, 0, 2, 4, 7, 6] = out423) = true) ∧
    (decide (fastSearch 6 11 [1, 0, 3, 5, 2, 7, 6, 4] = out424) = true) := by decide +kernel

theorem checked420 : fastSearch 6 11 [1, 0, 5, 3, 4, 2, 6, 7] = out420 :=
  of_decide_eq_true checkedBatch420.1

theorem checked421 : fastSearch 6 11 [1, 5, 3, 0, 2, 6, 4, 7] = out421 :=
  of_decide_eq_true checkedBatch420.2.1

theorem checked422 : fastSearch 6 11 [1, 5, 3, 0, 6, 4, 2, 7] = out422 :=
  of_decide_eq_true checkedBatch420.2.2.1

theorem checked423 : fastSearch 6 11 [1, 5, 3, 0, 2, 4, 7, 6] = out423 :=
  of_decide_eq_true checkedBatch420.2.2.2.1

theorem checked424 : fastSearch 6 11 [1, 0, 3, 5, 2, 7, 6, 4] = out424 :=
  of_decide_eq_true checkedBatch420.2.2.2.2

def out425 : List Schedule := []

def out426 : List Schedule := []

def out427 : List Schedule := []

def out428 : List Schedule := []

private theorem checkedBatch425 :
    (decide (fastSearch 6 11 [1, 5, 3, 0, 2, 7, 6, 4] = out425) = true) ∧
    (decide (fastSearch 6 11 [1, 3, 0, 5, 7, 6, 4, 2] = out426) = true) ∧
    (decide (fastSearch 6 11 [1, 0, 5, 3, 7, 6, 4, 2] = out427) = true) ∧
    (decide (fastSearch 6 11 [1, 5, 3, 0, 7, 6, 4, 2] = out428) = true) ∧
    (decide (fastNext 6 [1, 0, 3, 5, 2, 4, 6, 7] = [[[1], [0, 3, 5], [2], [4], [6], [7]],
      [[1], [0, 3], [5], [2, 4], [6], [7]],
      [[1], [0], [3, 5], [2, 4], [6], [7]],
      [[1], [0, 3, 5], [2], [4, 6], [7]],
      [[1], [0, 3, 5], [2, 4, 6], [7]],
      [[1], [0, 3, 5], [2], [4], [6, 7]],
      [[1], [0], [3], [5], [2], [4, 6, 7]],
      [[1], [0, 3, 5], [2], [4, 6, 7]],
      [[1], [0, 3], [5], [2, 4, 6, 7]],
      [[1], [0], [3, 5], [2, 4, 6, 7]],
      [[1], [0, 3, 5], [2, 4, 6, 7]]]) = true) := by decide +kernel

theorem checked425 : fastSearch 6 11 [1, 5, 3, 0, 2, 7, 6, 4] = out425 :=
  of_decide_eq_true checkedBatch425.1

theorem checked426 : fastSearch 6 11 [1, 3, 0, 5, 7, 6, 4, 2] = out426 :=
  of_decide_eq_true checkedBatch425.2.1

theorem checked427 : fastSearch 6 11 [1, 0, 5, 3, 7, 6, 4, 2] = out427 :=
  of_decide_eq_true checkedBatch425.2.2.1

theorem checked428 : fastSearch 6 11 [1, 5, 3, 0, 7, 6, 4, 2] = out428 :=
  of_decide_eq_true checkedBatch425.2.2.2.1

theorem next429 : fastNext 6 [1, 0, 3, 5, 2, 4, 6, 7] = [[[1], [0, 3, 5], [2], [4], [6], [7]], [[1], [0, 3], [5], [2, 4], [6], [7]], [[1], [0], [3, 5], [2, 4], [6], [7]], [[1], [0, 3, 5], [2], [4, 6], [7]], [[1], [0, 3, 5], [2, 4, 6], [7]], [[1], [0, 3, 5], [2], [4], [6, 7]], [[1], [0], [3], [5], [2], [4, 6, 7]], [[1], [0, 3, 5], [2], [4, 6, 7]], [[1], [0, 3], [5], [2, 4, 6, 7]], [[1], [0], [3, 5], [2, 4, 6, 7]], [[1], [0, 3, 5], [2, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch425.2.2.2.2

def out430 : List Schedule := []

def out431 : List Schedule := []

def out432 : List Schedule := []

def out433 : List Schedule := []

def out434 : List Schedule := []

private theorem checkedBatch430 :
    (decide (fastSearch 6 10 [3, 5, 0, 2, 1, 4, 6, 7] = out430) = true) ∧
    (decide (fastSearch 6 10 [3, 5, 0, 1, 4, 2, 6, 7] = out431) = true) ∧
    (decide (fastSearch 6 10 [3, 0, 5, 4, 2, 1, 6, 7] = out432) = true) ∧
    (decide (fastSearch 6 10 [3, 5, 0, 6, 4, 2, 1, 7] = out433) = true) ∧
    (decide (fastSearch 6 10 [3, 0, 5, 4, 2, 1, 7, 6] = out434) = true) := by decide +kernel

theorem checked430 : fastSearch 6 10 [3, 5, 0, 2, 1, 4, 6, 7] = out430 :=
  of_decide_eq_true checkedBatch430.1

theorem checked431 : fastSearch 6 10 [3, 5, 0, 1, 4, 2, 6, 7] = out431 :=
  of_decide_eq_true checkedBatch430.2.1

theorem checked432 : fastSearch 6 10 [3, 0, 5, 4, 2, 1, 6, 7] = out432 :=
  of_decide_eq_true checkedBatch430.2.2.1

theorem checked433 : fastSearch 6 10 [3, 5, 0, 6, 4, 2, 1, 7] = out433 :=
  of_decide_eq_true checkedBatch430.2.2.2.1

theorem checked434 : fastSearch 6 10 [3, 0, 5, 4, 2, 1, 7, 6] = out434 :=
  of_decide_eq_true checkedBatch430.2.2.2.2

def out435 : List Schedule := []

def out436 : List Schedule := []

def out437 : List Schedule := []

def out438 : List Schedule := []

def out439 : List Schedule := []

private theorem checkedBatch435 :
    (decide (fastSearch 6 10 [3, 0, 5, 1, 2, 7, 6, 4] = out435) = true) ∧
    (decide (fastSearch 6 10 [3, 5, 0, 2, 1, 7, 6, 4] = out436) = true) ∧
    (decide (fastSearch 6 10 [3, 5, 0, 1, 7, 6, 4, 2] = out437) = true) ∧
    (decide (fastSearch 6 10 [3, 0, 5, 7, 6, 4, 2, 1] = out438) = true) ∧
    (decide (fastSearch 6 10 [3, 5, 0, 7, 6, 4, 2, 1] = out439) = true) := by decide +kernel

theorem checked435 : fastSearch 6 10 [3, 0, 5, 1, 2, 7, 6, 4] = out435 :=
  of_decide_eq_true checkedBatch435.1

theorem checked436 : fastSearch 6 10 [3, 5, 0, 2, 1, 7, 6, 4] = out436 :=
  of_decide_eq_true checkedBatch435.2.1

theorem checked437 : fastSearch 6 10 [3, 5, 0, 1, 7, 6, 4, 2] = out437 :=
  of_decide_eq_true checkedBatch435.2.2.1

theorem checked438 : fastSearch 6 10 [3, 0, 5, 7, 6, 4, 2, 1] = out438 :=
  of_decide_eq_true checkedBatch435.2.2.2.1

theorem checked439 : fastSearch 6 10 [3, 5, 0, 7, 6, 4, 2, 1] = out439 :=
  of_decide_eq_true checkedBatch435.2.2.2.2

end MarkedDeterminantCoverage6
