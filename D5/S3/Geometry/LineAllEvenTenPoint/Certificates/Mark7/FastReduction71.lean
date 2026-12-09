/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction71
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction71.checked1420
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1420 : List Schedule := []

def out1421 : List Schedule := []

def out1422 : List Schedule := []

def out1423 : List Schedule := []

def out1424 : List Schedule := []

private theorem checkedBatch1420 :
    (decide (fastSearch 7 10 [3, 2, 0, 6, 1, 5, 4, 7] = out1420) = true) ∧
    (decide (fastSearch 7 10 [0, 6, 3, 2, 1, 5, 4, 7] = out1421) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 3, 6, 5, 1, 4, 7] = out1422) = true) ∧
    (decide (fastSearch 7 10 [0, 3, 2, 6, 5, 1, 4, 7] = out1423) = true) ∧
    (decide (fastSearch 7 10 [0, 2, 6, 3, 5, 1, 4, 7] = out1424) = true) := by decide +kernel

theorem checked1420 : fastSearch 7 10 [3, 2, 0, 6, 1, 5, 4, 7] = out1420 :=
  of_decide_eq_true checkedBatch1420.1

theorem checked1421 : fastSearch 7 10 [0, 6, 3, 2, 1, 5, 4, 7] = out1421 :=
  of_decide_eq_true checkedBatch1420.2.1

theorem checked1422 : fastSearch 7 10 [2, 0, 3, 6, 5, 1, 4, 7] = out1422 :=
  of_decide_eq_true checkedBatch1420.2.2.1

theorem checked1423 : fastSearch 7 10 [0, 3, 2, 6, 5, 1, 4, 7] = out1423 :=
  of_decide_eq_true checkedBatch1420.2.2.2.1

theorem checked1424 : fastSearch 7 10 [0, 2, 6, 3, 5, 1, 4, 7] = out1424 :=
  of_decide_eq_true checkedBatch1420.2.2.2.2

def out1425 : List Schedule := []

def out1426 : List Schedule := []

def out1427 : List Schedule := []

def out1428 : List Schedule := []

def out1429 : List Schedule := []

private theorem checkedBatch1425 :
    (decide (fastSearch 7 10 [3, 2, 0, 6, 1, 5, 7, 4] = out1425) = true) ∧
    (decide (fastSearch 7 10 [0, 6, 3, 2, 1, 5, 7, 4] = out1426) = true) ∧
    (decide (fastSearch 7 10 [6, 3, 2, 0, 1, 5, 7, 4] = out1427) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 6, 3, 5, 1, 7, 4] = out1428) = true) ∧
    (decide (fastSearch 7 10 [6, 3, 2, 0, 5, 1, 7, 4] = out1429) = true) := by decide +kernel

theorem checked1425 : fastSearch 7 10 [3, 2, 0, 6, 1, 5, 7, 4] = out1425 :=
  of_decide_eq_true checkedBatch1425.1

theorem checked1426 : fastSearch 7 10 [0, 6, 3, 2, 1, 5, 7, 4] = out1426 :=
  of_decide_eq_true checkedBatch1425.2.1

theorem checked1427 : fastSearch 7 10 [6, 3, 2, 0, 1, 5, 7, 4] = out1427 :=
  of_decide_eq_true checkedBatch1425.2.2.1

theorem checked1428 : fastSearch 7 10 [2, 0, 6, 3, 5, 1, 7, 4] = out1428 :=
  of_decide_eq_true checkedBatch1425.2.2.2.1

theorem checked1429 : fastSearch 7 10 [6, 3, 2, 0, 5, 1, 7, 4] = out1429 :=
  of_decide_eq_true checkedBatch1425.2.2.2.2

def out1431 : List Schedule := []

def out1432 : List Schedule := []

def out1433 : List Schedule := []

def out1434 : List Schedule := []

private theorem checkedBatch1430 :
    (decide (fastNext 7 [0, 2, 3, 6, 1, 5, 4, 7] = [[[0, 2, 3], [6], [1], [5], [4], [7]],
      [[0, 2], [3, 6], [1], [5], [4], [7]],
      [[0], [2, 3, 6], [1], [5], [4], [7]],
      [[0, 2], [3], [6], [1, 5], [4], [7]],
      [[0], [2, 3], [6], [1, 5], [4], [7]],
      [[0], [2], [3, 6], [1, 5], [4], [7]],
      [[0, 2, 3], [6], [1], [5], [4, 7]],
      [[0], [2, 3, 6], [1], [5], [4, 7]],
      [[0, 2, 3, 6], [1], [5], [4, 7]],
      [[0, 2], [3, 6], [1, 5], [4, 7]],
      [[0, 2, 3, 6], [1, 5], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [3, 2, 0, 6, 1, 5, 4, 7] = out1431) = true) ∧
    (decide (fastSearch 7 11 [3, 2, 0, 1, 6, 4, 7, 5] = out1432) = true) ∧
    (decide (fastSearch 7 11 [3, 2, 0, 1, 6, 7, 5, 4] = out1433) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 3, 6, 1, 7, 5, 4] = out1434) = true) := by decide +kernel

theorem next1430 : fastNext 7 [0, 2, 3, 6, 1, 5, 4, 7] = [[[0, 2, 3], [6], [1], [5], [4], [7]], [[0, 2], [3, 6], [1], [5], [4], [7]], [[0], [2, 3, 6], [1], [5], [4], [7]], [[0, 2], [3], [6], [1, 5], [4], [7]], [[0], [2, 3], [6], [1, 5], [4], [7]], [[0], [2], [3, 6], [1, 5], [4], [7]], [[0, 2, 3], [6], [1], [5], [4, 7]], [[0], [2, 3, 6], [1], [5], [4, 7]], [[0, 2, 3, 6], [1], [5], [4, 7]], [[0, 2], [3, 6], [1, 5], [4, 7]], [[0, 2, 3, 6], [1, 5], [4, 7]]] :=
  of_decide_eq_true checkedBatch1430.1

theorem checked1431 : fastSearch 7 11 [3, 2, 0, 6, 1, 5, 4, 7] = out1431 :=
  of_decide_eq_true checkedBatch1430.2.1

theorem checked1432 : fastSearch 7 11 [3, 2, 0, 1, 6, 4, 7, 5] = out1432 :=
  of_decide_eq_true checkedBatch1430.2.2.1

theorem checked1433 : fastSearch 7 11 [3, 2, 0, 1, 6, 7, 5, 4] = out1433 :=
  of_decide_eq_true checkedBatch1430.2.2.2.1

theorem checked1434 : fastSearch 7 11 [2, 0, 3, 6, 1, 7, 5, 4] = out1434 :=
  of_decide_eq_true checkedBatch1430.2.2.2.2

def out1435 : List Schedule := []

def out1436 : List Schedule := []

def out1438 : List Schedule := []

def out1439 : List Schedule := []

private theorem checkedBatch1435 :
    (decide (fastSearch 7 11 [0, 3, 2, 6, 1, 7, 5, 4] = out1435) = true) ∧
    (decide (fastSearch 7 11 [3, 2, 0, 6, 1, 7, 5, 4] = out1436) = true) ∧
    (decide (fastNext 7 [0, 2, 3, 1, 6, 4, 5, 7] = [[[0, 2, 3], [1], [6], [4], [5], [7]],
      [[0, 2], [3], [1, 6], [4], [5], [7]],
      [[0], [2, 3], [1, 6], [4], [5], [7]],
      [[0, 2], [3], [1], [6], [4, 5], [7]],
      [[0], [2, 3], [1], [6], [4, 5], [7]],
      [[0], [2], [3], [1, 6], [4, 5], [7]],
      [[0, 2, 3], [1, 6], [4, 5], [7]],
      [[0, 2, 3], [1], [6], [4], [5, 7]],
      [[0, 2, 3], [1], [6], [4, 5, 7]],
      [[0, 2], [3], [1, 6], [4, 5, 7]],
      [[0], [2, 3], [1, 6], [4, 5, 7]],
      [[0, 2, 3], [1, 6], [4, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [2, 6, 0, 4, 1, 3, 5, 7] = out1438) = true) ∧
    (decide (fastSearch 7 10 [2, 6, 0, 1, 4, 5, 3, 7] = out1439) = true) := by decide +kernel

theorem checked1435 : fastSearch 7 11 [0, 3, 2, 6, 1, 7, 5, 4] = out1435 :=
  of_decide_eq_true checkedBatch1435.1

theorem checked1436 : fastSearch 7 11 [3, 2, 0, 6, 1, 7, 5, 4] = out1436 :=
  of_decide_eq_true checkedBatch1435.2.1

theorem next1437 : fastNext 7 [0, 2, 3, 1, 6, 4, 5, 7] = [[[0, 2, 3], [1], [6], [4], [5], [7]], [[0, 2], [3], [1, 6], [4], [5], [7]], [[0], [2, 3], [1, 6], [4], [5], [7]], [[0, 2], [3], [1], [6], [4, 5], [7]], [[0], [2, 3], [1], [6], [4, 5], [7]], [[0], [2], [3], [1, 6], [4, 5], [7]], [[0, 2, 3], [1, 6], [4, 5], [7]], [[0, 2, 3], [1], [6], [4], [5, 7]], [[0, 2, 3], [1], [6], [4, 5, 7]], [[0, 2], [3], [1, 6], [4, 5, 7]], [[0], [2, 3], [1, 6], [4, 5, 7]], [[0, 2, 3], [1, 6], [4, 5, 7]]] :=
  of_decide_eq_true checkedBatch1435.2.2.1

theorem checked1438 : fastSearch 7 10 [2, 6, 0, 4, 1, 3, 5, 7] = out1438 :=
  of_decide_eq_true checkedBatch1435.2.2.2.1

theorem checked1439 : fastSearch 7 10 [2, 6, 0, 1, 4, 5, 3, 7] = out1439 :=
  of_decide_eq_true checkedBatch1435.2.2.2.2

end MarkedDeterminantCoverage7
