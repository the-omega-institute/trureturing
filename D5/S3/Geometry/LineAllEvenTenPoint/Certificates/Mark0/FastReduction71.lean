/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction71
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction71.checked1420
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1420 : List Schedule := []

def out1421 : List Schedule := []

def out1422 : List Schedule := []

def out1423 : List Schedule := []

def out1424 : List Schedule := []

private theorem checkedBatch1420 :
    (decide (fastSearch 0 10 [4, 1, 0, 7, 3, 2, 6, 5] = out1420) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 4, 3, 7, 6, 5, 2] = out1421) = true) ∧
    (decide (fastSearch 0 10 [1, 0, 4, 3, 7, 6, 5, 2] = out1422) = true) ∧
    (decide (fastSearch 0 10 [4, 1, 0, 3, 7, 6, 5, 2] = out1423) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 1, 7, 3, 6, 5, 2] = out1424) = true) := by decide +kernel

theorem checked1420 : fastSearch 0 10 [4, 1, 0, 7, 3, 2, 6, 5] = out1420 :=
  of_decide_eq_true checkedBatch1420.1

theorem checked1421 : fastSearch 0 10 [0, 1, 4, 3, 7, 6, 5, 2] = out1421 :=
  of_decide_eq_true checkedBatch1420.2.1

theorem checked1422 : fastSearch 0 10 [1, 0, 4, 3, 7, 6, 5, 2] = out1422 :=
  of_decide_eq_true checkedBatch1420.2.2.1

theorem checked1423 : fastSearch 0 10 [4, 1, 0, 3, 7, 6, 5, 2] = out1423 :=
  of_decide_eq_true checkedBatch1420.2.2.2.1

theorem checked1424 : fastSearch 0 10 [0, 4, 1, 7, 3, 6, 5, 2] = out1424 :=
  of_decide_eq_true checkedBatch1420.2.2.2.2

def out1425 : List Schedule := []

def out1427 : List Schedule := []

def out1428 : List Schedule := []

def out1429 : List Schedule := []

private theorem checkedBatch1425 :
    (decide (fastSearch 0 10 [4, 1, 0, 7, 3, 6, 5, 2] = out1425) = true) ∧
    (decide (fastNext 0 [0, 1, 4, 3, 7, 2, 5, 6] = [[[0], [1, 4], [3, 7], [2], [5], [6]],
      [[0], [1, 4], [3], [7], [2, 5], [6]],
      [[0], [1], [4], [3, 7], [2, 5], [6]],
      [[0, 1, 4], [3, 7], [2, 5], [6]],
      [[0], [1, 4], [3], [7], [2], [5, 6]],
      [[0], [1], [4], [3, 7], [2], [5, 6]],
      [[0, 1, 4], [3, 7], [2], [5, 6]],
      [[0], [1], [4], [3], [7], [2, 5, 6]],
      [[0, 1], [4], [3], [7], [2, 5, 6]],
      [[0, 1, 4], [3], [7], [2, 5, 6]],
      [[0], [1, 4], [3, 7], [2, 5, 6]],
      [[0, 1, 4], [3, 7], [2, 5, 6]]]) = true) ∧
    (decide (fastSearch 0 11 [4, 3, 1, 0, 7, 2, 5, 6] = out1427) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 3, 1, 7, 2, 6, 5] = out1428) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 7, 4, 3, 2, 6, 5] = out1429) = true) := by decide +kernel

theorem checked1425 : fastSearch 0 10 [4, 1, 0, 7, 3, 6, 5, 2] = out1425 :=
  of_decide_eq_true checkedBatch1425.1

theorem next1426 : fastNext 0 [0, 1, 4, 3, 7, 2, 5, 6] = [[[0], [1, 4], [3, 7], [2], [5], [6]], [[0], [1, 4], [3], [7], [2, 5], [6]], [[0], [1], [4], [3, 7], [2, 5], [6]], [[0, 1, 4], [3, 7], [2, 5], [6]], [[0], [1, 4], [3], [7], [2], [5, 6]], [[0], [1], [4], [3, 7], [2], [5, 6]], [[0, 1, 4], [3, 7], [2], [5, 6]], [[0], [1], [4], [3], [7], [2, 5, 6]], [[0, 1], [4], [3], [7], [2, 5, 6]], [[0, 1, 4], [3], [7], [2, 5, 6]], [[0], [1, 4], [3, 7], [2, 5, 6]], [[0, 1, 4], [3, 7], [2, 5, 6]]] :=
  of_decide_eq_true checkedBatch1425.2.1

theorem checked1427 : fastSearch 0 11 [4, 3, 1, 0, 7, 2, 5, 6] = out1427 :=
  of_decide_eq_true checkedBatch1425.2.2.1

theorem checked1428 : fastSearch 0 10 [0, 4, 3, 1, 7, 2, 6, 5] = out1428 :=
  of_decide_eq_true checkedBatch1425.2.2.2.1

theorem checked1429 : fastSearch 0 10 [0, 1, 7, 4, 3, 2, 6, 5] = out1429 :=
  of_decide_eq_true checkedBatch1425.2.2.2.2

def out1430 : List Schedule := []

def out1431 : List Schedule := []

def out1432 : List Schedule := []

def out1433 : List Schedule := []

def out1434 : List Schedule := []

private theorem checkedBatch1430 :
    (decide (fastSearch 0 10 [1, 0, 7, 4, 3, 2, 6, 5] = out1430) = true) ∧
    (decide (fastSearch 0 10 [7, 4, 3, 1, 0, 2, 6, 5] = out1431) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 1, 4, 7, 6, 2, 5] = out1432) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 4, 3, 7, 6, 2, 5] = out1433) = true) ∧
    (decide (fastSearch 0 10 [4, 3, 1, 0, 7, 6, 2, 5] = out1434) = true) := by decide +kernel

theorem checked1430 : fastSearch 0 10 [1, 0, 7, 4, 3, 2, 6, 5] = out1430 :=
  of_decide_eq_true checkedBatch1430.1

theorem checked1431 : fastSearch 0 10 [7, 4, 3, 1, 0, 2, 6, 5] = out1431 :=
  of_decide_eq_true checkedBatch1430.2.1

theorem checked1432 : fastSearch 0 10 [0, 3, 1, 4, 7, 6, 2, 5] = out1432 :=
  of_decide_eq_true checkedBatch1430.2.2.1

theorem checked1433 : fastSearch 0 10 [0, 1, 4, 3, 7, 6, 2, 5] = out1433 :=
  of_decide_eq_true checkedBatch1430.2.2.2.1

theorem checked1434 : fastSearch 0 10 [4, 3, 1, 0, 7, 6, 2, 5] = out1434 :=
  of_decide_eq_true checkedBatch1430.2.2.2.2

def out1435 : List Schedule := []

def out1436 : List Schedule := []

def out1437 : List Schedule := []

def out1439 : List Schedule := []

private theorem checkedBatch1435 :
    (decide (fastSearch 0 10 [0, 1, 3, 7, 4, 6, 2, 5] = out1435) = true) ∧
    (decide (fastSearch 0 10 [3, 1, 0, 7, 4, 6, 2, 5] = out1436) = true) ∧
    (decide (fastSearch 0 10 [7, 4, 3, 1, 0, 6, 2, 5] = out1437) = true) ∧
    (decide (fastNext 0 [0, 1, 3, 4, 7, 2, 6, 5] = [[[0], [1, 3, 4], [7], [2], [6], [5]],
      [[0], [1, 3], [4, 7], [2], [6], [5]],
      [[0], [1], [3, 4, 7], [2], [6], [5]],
      [[0, 1], [3, 4, 7], [2], [6], [5]],
      [[0, 1, 3, 4, 7], [2], [6], [5]],
      [[0], [1, 3], [4], [7], [2, 6], [5]],
      [[0], [1], [3, 4], [7], [2, 6], [5]],
      [[0, 1, 3, 4], [7], [2, 6], [5]],
      [[0], [1], [3], [4, 7], [2, 6], [5]],
      [[0, 1, 3], [4, 7], [2, 6], [5]],
      [[0, 1, 3, 4, 7], [2, 6], [5]]]) = true) ∧
    (decide (fastSearch 0 11 [3, 1, 0, 4, 7, 2, 6, 5] = out1439) = true) := by decide +kernel

theorem checked1435 : fastSearch 0 10 [0, 1, 3, 7, 4, 6, 2, 5] = out1435 :=
  of_decide_eq_true checkedBatch1435.1

theorem checked1436 : fastSearch 0 10 [3, 1, 0, 7, 4, 6, 2, 5] = out1436 :=
  of_decide_eq_true checkedBatch1435.2.1

theorem checked1437 : fastSearch 0 10 [7, 4, 3, 1, 0, 6, 2, 5] = out1437 :=
  of_decide_eq_true checkedBatch1435.2.2.1

theorem next1438 : fastNext 0 [0, 1, 3, 4, 7, 2, 6, 5] = [[[0], [1, 3, 4], [7], [2], [6], [5]], [[0], [1, 3], [4, 7], [2], [6], [5]], [[0], [1], [3, 4, 7], [2], [6], [5]], [[0, 1], [3, 4, 7], [2], [6], [5]], [[0, 1, 3, 4, 7], [2], [6], [5]], [[0], [1, 3], [4], [7], [2, 6], [5]], [[0], [1], [3, 4], [7], [2, 6], [5]], [[0, 1, 3, 4], [7], [2, 6], [5]], [[0], [1], [3], [4, 7], [2, 6], [5]], [[0, 1, 3], [4, 7], [2, 6], [5]], [[0, 1, 3, 4, 7], [2, 6], [5]]] :=
  of_decide_eq_true checkedBatch1435.2.2.2.1

theorem checked1439 : fastSearch 0 11 [3, 1, 0, 4, 7, 2, 6, 5] = out1439 :=
  of_decide_eq_true checkedBatch1435.2.2.2.2

end MarkedDeterminantCoverage0
