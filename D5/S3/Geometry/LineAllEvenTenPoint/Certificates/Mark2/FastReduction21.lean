/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction21
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction21.checked420
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out420 : List Schedule := []

def out422 : List Schedule := []

def out423 : List Schedule := []

def out424 : List Schedule := []

private theorem checkedBatch420 :
    (decide (fastSearch 2 11 [1, 3, 2, 0, 7, 5, 4, 6] = out420) = true) ∧
    (decide (fastNext 2 [1, 3, 2, 0, 4, 5, 7, 6] = [[[1, 3], [2], [0, 4], [5], [7], [6]],
      [[1, 3], [2], [0], [4, 5], [7], [6]],
      [[1], [3], [2], [0, 4, 5], [7], [6]],
      [[1, 3], [2], [0], [4], [5, 7], [6]],
      [[1], [3], [2], [0, 4], [5, 7], [6]],
      [[1], [3], [2], [0], [4, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 2 12 [1, 2, 0, 5, 4, 3, 7, 6] = out422) = true) ∧
    (decide (fastSearch 2 12 [1, 5, 4, 3, 2, 0, 7, 6] = out423) = true) ∧
    (decide (fastSearch 2 10 [4, 1, 2, 3, 0, 7, 5, 6] = out424) = true) := by decide +kernel

theorem checked420 : fastSearch 2 11 [1, 3, 2, 0, 7, 5, 4, 6] = out420 :=
  of_decide_eq_true checkedBatch420.1

theorem next421 : fastNext 2 [1, 3, 2, 0, 4, 5, 7, 6] = [[[1, 3], [2], [0, 4], [5], [7], [6]], [[1, 3], [2], [0], [4, 5], [7], [6]], [[1], [3], [2], [0, 4, 5], [7], [6]], [[1, 3], [2], [0], [4], [5, 7], [6]], [[1], [3], [2], [0, 4], [5, 7], [6]], [[1], [3], [2], [0], [4, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch420.2.1

theorem checked422 : fastSearch 2 12 [1, 2, 0, 5, 4, 3, 7, 6] = out422 :=
  of_decide_eq_true checkedBatch420.2.2.1

theorem checked423 : fastSearch 2 12 [1, 5, 4, 3, 2, 0, 7, 6] = out423 :=
  of_decide_eq_true checkedBatch420.2.2.2.1

theorem checked424 : fastSearch 2 10 [4, 1, 2, 3, 0, 7, 5, 6] = out424 :=
  of_decide_eq_true checkedBatch420.2.2.2.2

def out425 : List Schedule := []

def out426 : List Schedule := []

def out427 : List Schedule := []

def out428 : List Schedule := []

def out429 : List Schedule := []

private theorem checkedBatch425 :
    (decide (fastSearch 2 10 [4, 1, 2, 0, 7, 3, 5, 6] = out425) = true) ∧
    (decide (fastSearch 2 10 [1, 4, 2, 7, 3, 0, 5, 6] = out426) = true) ∧
    (decide (fastSearch 2 10 [4, 1, 2, 0, 3, 7, 6, 5] = out427) = true) ∧
    (decide (fastSearch 2 10 [1, 4, 2, 3, 0, 7, 6, 5] = out428) = true) ∧
    (decide (fastSearch 2 10 [1, 4, 2, 0, 7, 3, 6, 5] = out429) = true) := by decide +kernel

theorem checked425 : fastSearch 2 10 [4, 1, 2, 0, 7, 3, 5, 6] = out425 :=
  of_decide_eq_true checkedBatch425.1

theorem checked426 : fastSearch 2 10 [1, 4, 2, 7, 3, 0, 5, 6] = out426 :=
  of_decide_eq_true checkedBatch425.2.1

theorem checked427 : fastSearch 2 10 [4, 1, 2, 0, 3, 7, 6, 5] = out427 :=
  of_decide_eq_true checkedBatch425.2.2.1

theorem checked428 : fastSearch 2 10 [1, 4, 2, 3, 0, 7, 6, 5] = out428 :=
  of_decide_eq_true checkedBatch425.2.2.2.1

theorem checked429 : fastSearch 2 10 [1, 4, 2, 0, 7, 3, 6, 5] = out429 :=
  of_decide_eq_true checkedBatch425.2.2.2.2

def out430 : List Schedule := []

def out432 : List Schedule := []

def out433 : List Schedule := []

private theorem checkedBatch430 :
    (decide (fastSearch 2 10 [4, 1, 2, 7, 3, 0, 6, 5] = out430) = true) ∧
    (decide (fastNext 2 [1, 4, 2, 0, 3, 7, 5, 6] = [[[1, 4], [2], [0, 3], [7], [5], [6]],
      [[1, 4], [2], [0], [3, 7], [5], [6]],
      [[1], [4], [2], [0, 3, 7], [5], [6]],
      [[1, 4], [2], [0], [3], [7], [5, 6]],
      [[1], [4], [2], [0, 3], [7], [5, 6]],
      [[1], [4], [2], [0], [3, 7], [5, 6]],
      [[1, 4], [2], [0, 3, 7], [5, 6]]]) = true) ∧
    (decide (fastSearch 2 11 [1, 0, 2, 4, 7, 3, 6, 5] = out432) = true) ∧
    (decide (fastSearch 2 11 [1, 4, 2, 0, 7, 3, 6, 5] = out433) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 4, 3, 7, 5, 6] = [[[1], [0, 2, 4], [3], [7], [5], [6]],
      [[1], [0], [2], [4], [3, 7], [5, 6]],
      [[1], [0, 2, 4], [3, 7], [5, 6]]]) = true) := by decide +kernel

theorem checked430 : fastSearch 2 10 [4, 1, 2, 7, 3, 0, 6, 5] = out430 :=
  of_decide_eq_true checkedBatch430.1

theorem next431 : fastNext 2 [1, 4, 2, 0, 3, 7, 5, 6] = [[[1, 4], [2], [0, 3], [7], [5], [6]], [[1, 4], [2], [0], [3, 7], [5], [6]], [[1], [4], [2], [0, 3, 7], [5], [6]], [[1, 4], [2], [0], [3], [7], [5, 6]], [[1], [4], [2], [0, 3], [7], [5, 6]], [[1], [4], [2], [0], [3, 7], [5, 6]], [[1, 4], [2], [0, 3, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch430.2.1

theorem checked432 : fastSearch 2 11 [1, 0, 2, 4, 7, 3, 6, 5] = out432 :=
  of_decide_eq_true checkedBatch430.2.2.1

theorem checked433 : fastSearch 2 11 [1, 4, 2, 0, 7, 3, 6, 5] = out433 :=
  of_decide_eq_true checkedBatch430.2.2.2.1

theorem next434 : fastNext 2 [1, 0, 2, 4, 3, 7, 5, 6] = [[[1], [0, 2, 4], [3], [7], [5], [6]], [[1], [0], [2], [4], [3, 7], [5, 6]], [[1], [0, 2, 4], [3, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch430.2.2.2.2

def out435 : List Schedule := []

def out436 : List Schedule := []

def out437 : List Schedule := []

def out438 : List Schedule := []

def out439 : List Schedule := []

private theorem checkedBatch435 :
    (decide (fastSearch 2 12 [1, 4, 3, 2, 0, 7, 5, 6] = out435) = true) ∧
    (decide (fastSearch 2 12 [1, 0, 2, 3, 7, 5, 4, 6] = out436) = true) ∧
    (decide (fastSearch 2 11 [1, 2, 7, 3, 0, 5, 4, 6] = out437) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 7, 3, 0, 5, 4, 6] = out438) = true) ∧
    (decide (fastSearch 2 11 [1, 2, 3, 0, 7, 5, 6, 4] = out439) = true) := by decide +kernel

theorem checked435 : fastSearch 2 12 [1, 4, 3, 2, 0, 7, 5, 6] = out435 :=
  of_decide_eq_true checkedBatch435.1

theorem checked436 : fastSearch 2 12 [1, 0, 2, 3, 7, 5, 4, 6] = out436 :=
  of_decide_eq_true checkedBatch435.2.1

theorem checked437 : fastSearch 2 11 [1, 2, 7, 3, 0, 5, 4, 6] = out437 :=
  of_decide_eq_true checkedBatch435.2.2.1

theorem checked438 : fastSearch 2 11 [2, 1, 7, 3, 0, 5, 4, 6] = out438 :=
  of_decide_eq_true checkedBatch435.2.2.2.1

theorem checked439 : fastSearch 2 11 [1, 2, 3, 0, 7, 5, 6, 4] = out439 :=
  of_decide_eq_true checkedBatch435.2.2.2.2

end MarkedDeterminantCoverage2
