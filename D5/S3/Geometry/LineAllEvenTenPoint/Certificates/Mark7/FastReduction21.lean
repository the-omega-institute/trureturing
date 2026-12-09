/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction21
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction21.checked420
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out420 : List Schedule := []

def out421 : List Schedule := []

def out422 : List Schedule := []

def out423 : List Schedule := []

private theorem checkedBatch420 :
    (decide (fastSearch 7 9 [4, 1, 6, 2, 0, 7, 5, 3] = out420) = true) ∧
    (decide (fastSearch 7 9 [4, 1, 2, 6, 7, 5, 3, 0] = out421) = true) ∧
    (decide (fastSearch 7 9 [1, 4, 6, 2, 7, 5, 3, 0] = out422) = true) ∧
    (decide (fastSearch 7 9 [4, 1, 6, 2, 7, 5, 3, 0] = out423) = true) ∧
    (decide (fastNext 7 [1, 4, 2, 6, 0, 3, 5, 7] = [[[1, 4], [2, 6], [0], [3], [5], [7]],
      [[1, 4], [2], [6], [0, 3], [5], [7]],
      [[1], [4], [2, 6], [0, 3], [5], [7]],
      [[1, 4], [2], [6], [0], [3, 5], [7]],
      [[1], [4], [2, 6], [0], [3, 5], [7]],
      [[1], [4], [2], [6], [0, 3, 5], [7]],
      [[1, 4], [2, 6], [0, 3, 5], [7]],
      [[1, 4], [2, 6], [0, 3], [5, 7]],
      [[1, 4], [2, 6], [0], [3, 5, 7]],
      [[1, 4], [2], [6], [0, 3, 5, 7]],
      [[1], [4], [2, 6], [0, 3, 5, 7]],
      [[1, 4], [2, 6], [0, 3, 5, 7]]]) = true) := by decide +kernel

theorem checked420 : fastSearch 7 9 [4, 1, 6, 2, 0, 7, 5, 3] = out420 :=
  of_decide_eq_true checkedBatch420.1

theorem checked421 : fastSearch 7 9 [4, 1, 2, 6, 7, 5, 3, 0] = out421 :=
  of_decide_eq_true checkedBatch420.2.1

theorem checked422 : fastSearch 7 9 [1, 4, 6, 2, 7, 5, 3, 0] = out422 :=
  of_decide_eq_true checkedBatch420.2.2.1

theorem checked423 : fastSearch 7 9 [4, 1, 6, 2, 7, 5, 3, 0] = out423 :=
  of_decide_eq_true checkedBatch420.2.2.2.1

theorem next424 : fastNext 7 [1, 4, 2, 6, 0, 3, 5, 7] = [[[1, 4], [2, 6], [0], [3], [5], [7]], [[1, 4], [2], [6], [0, 3], [5], [7]], [[1], [4], [2, 6], [0, 3], [5], [7]], [[1, 4], [2], [6], [0], [3, 5], [7]], [[1], [4], [2, 6], [0], [3, 5], [7]], [[1], [4], [2], [6], [0, 3, 5], [7]], [[1, 4], [2, 6], [0, 3, 5], [7]], [[1, 4], [2, 6], [0, 3], [5, 7]], [[1, 4], [2, 6], [0], [3, 5, 7]], [[1, 4], [2], [6], [0, 3, 5, 7]], [[1], [4], [2, 6], [0, 3, 5, 7]], [[1, 4], [2, 6], [0, 3, 5, 7]]] :=
  of_decide_eq_true checkedBatch420.2.2.2.2

def out425 : List Schedule := []

def out426 : List Schedule := []

def out427 : List Schedule := []

def out428 : List Schedule := []

def out429 : List Schedule := []

private theorem checkedBatch425 :
    (decide (fastSearch 7 9 [4, 2, 1, 6, 0, 5, 3, 7] = out425) = true) ∧
    (decide (fastSearch 7 9 [2, 1, 6, 4, 0, 5, 3, 7] = out426) = true) ∧
    (decide (fastSearch 7 9 [1, 6, 4, 2, 0, 5, 3, 7] = out427) = true) ∧
    (decide (fastSearch 7 9 [2, 1, 4, 6, 5, 0, 3, 7] = out428) = true) ∧
    (decide (fastSearch 7 9 [1, 4, 2, 6, 5, 0, 3, 7] = out429) = true) := by decide +kernel

theorem checked425 : fastSearch 7 9 [4, 2, 1, 6, 0, 5, 3, 7] = out425 :=
  of_decide_eq_true checkedBatch425.1

theorem checked426 : fastSearch 7 9 [2, 1, 6, 4, 0, 5, 3, 7] = out426 :=
  of_decide_eq_true checkedBatch425.2.1

theorem checked427 : fastSearch 7 9 [1, 6, 4, 2, 0, 5, 3, 7] = out427 :=
  of_decide_eq_true checkedBatch425.2.2.1

theorem checked428 : fastSearch 7 9 [2, 1, 4, 6, 5, 0, 3, 7] = out428 :=
  of_decide_eq_true checkedBatch425.2.2.2.1

theorem checked429 : fastSearch 7 9 [1, 4, 2, 6, 5, 0, 3, 7] = out429 :=
  of_decide_eq_true checkedBatch425.2.2.2.2

def out430 : List Schedule := []

def out431 : List Schedule := []

def out432 : List Schedule := []

def out433 : List Schedule := []

def out434 : List Schedule := []

private theorem checkedBatch430 :
    (decide (fastSearch 7 9 [1, 2, 6, 4, 5, 0, 3, 7] = out430) = true) ∧
    (decide (fastSearch 7 9 [4, 2, 1, 6, 0, 5, 7, 3] = out431) = true) ∧
    (decide (fastSearch 7 9 [1, 6, 4, 2, 0, 5, 7, 3] = out432) = true) ∧
    (decide (fastSearch 7 9 [6, 4, 2, 1, 0, 5, 7, 3] = out433) = true) ∧
    (decide (fastSearch 7 9 [2, 1, 6, 4, 5, 0, 7, 3] = out434) = true) := by decide +kernel

theorem checked430 : fastSearch 7 9 [1, 2, 6, 4, 5, 0, 3, 7] = out430 :=
  of_decide_eq_true checkedBatch430.1

theorem checked431 : fastSearch 7 9 [4, 2, 1, 6, 0, 5, 7, 3] = out431 :=
  of_decide_eq_true checkedBatch430.2.1

theorem checked432 : fastSearch 7 9 [1, 6, 4, 2, 0, 5, 7, 3] = out432 :=
  of_decide_eq_true checkedBatch430.2.2.1

theorem checked433 : fastSearch 7 9 [6, 4, 2, 1, 0, 5, 7, 3] = out433 :=
  of_decide_eq_true checkedBatch430.2.2.2.1

theorem checked434 : fastSearch 7 9 [2, 1, 6, 4, 5, 0, 7, 3] = out434 :=
  of_decide_eq_true checkedBatch430.2.2.2.2

def out435 : List Schedule := []

def out437 : List Schedule := []

def out438 : List Schedule := []

def out439 : List Schedule := []

private theorem checkedBatch435 :
    (decide (fastSearch 7 9 [6, 4, 2, 1, 5, 0, 7, 3] = out435) = true) ∧
    (decide (fastNext 7 [1, 2, 4, 6, 0, 5, 3, 7] = [[[1, 2, 4], [6], [0], [5], [3], [7]],
      [[1, 2], [4, 6], [0], [5], [3], [7]],
      [[1], [2, 4, 6], [0], [5], [3], [7]],
      [[1, 2], [4], [6], [0, 5], [3], [7]],
      [[1], [2, 4], [6], [0, 5], [3], [7]],
      [[1], [2], [4, 6], [0, 5], [3], [7]],
      [[1, 2, 4], [6], [0], [5], [3, 7]],
      [[1], [2, 4, 6], [0], [5], [3, 7]],
      [[1, 2, 4, 6], [0], [5], [3, 7]],
      [[1, 2], [4, 6], [0, 5], [3, 7]],
      [[1, 2, 4, 6], [0, 5], [3, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 1, 6, 0, 5, 3, 7] = out437) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 1, 0, 6, 3, 7, 5] = out438) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 1, 0, 6, 7, 5, 3] = out439) = true) := by decide +kernel

theorem checked435 : fastSearch 7 9 [6, 4, 2, 1, 5, 0, 7, 3] = out435 :=
  of_decide_eq_true checkedBatch435.1

theorem next436 : fastNext 7 [1, 2, 4, 6, 0, 5, 3, 7] = [[[1, 2, 4], [6], [0], [5], [3], [7]], [[1, 2], [4, 6], [0], [5], [3], [7]], [[1], [2, 4, 6], [0], [5], [3], [7]], [[1, 2], [4], [6], [0, 5], [3], [7]], [[1], [2, 4], [6], [0, 5], [3], [7]], [[1], [2], [4, 6], [0, 5], [3], [7]], [[1, 2, 4], [6], [0], [5], [3, 7]], [[1], [2, 4, 6], [0], [5], [3, 7]], [[1, 2, 4, 6], [0], [5], [3, 7]], [[1, 2], [4, 6], [0, 5], [3, 7]], [[1, 2, 4, 6], [0, 5], [3, 7]]] :=
  of_decide_eq_true checkedBatch435.2.1

theorem checked437 : fastSearch 7 10 [4, 2, 1, 6, 0, 5, 3, 7] = out437 :=
  of_decide_eq_true checkedBatch435.2.2.1

theorem checked438 : fastSearch 7 10 [4, 2, 1, 0, 6, 3, 7, 5] = out438 :=
  of_decide_eq_true checkedBatch435.2.2.2.1

theorem checked439 : fastSearch 7 10 [4, 2, 1, 0, 6, 7, 5, 3] = out439 :=
  of_decide_eq_true checkedBatch435.2.2.2.2

end MarkedDeterminantCoverage7
