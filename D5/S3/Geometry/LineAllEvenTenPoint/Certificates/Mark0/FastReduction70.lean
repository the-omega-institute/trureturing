/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction70
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction70.checked1400
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1400 : List Schedule := []

def out1401 : List Schedule := []

def out1402 : List Schedule := []

def out1404 : List Schedule := []

private theorem checkedBatch1400 :
    (decide (fastSearch 0 11 [0, 3, 1, 2, 7, 4, 6, 5] = out1400) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 2, 1, 7, 4, 6, 5] = out1401) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 7, 4, 2, 1, 6, 5] = out1402) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 2, 4, 7, 5, 6] = [[[0], [3], [1, 2, 4], [7], [5], [6]],
      [[0, 3], [1, 2, 4], [7], [5], [6]],
      [[0], [3], [1, 2], [4, 7], [5], [6]],
      [[0], [3], [1], [2, 4, 7], [5], [6]],
      [[0, 3], [1], [2, 4, 7], [5], [6]],
      [[0, 3], [1, 2, 4, 7], [5], [6]],
      [[0], [3], [1, 2], [4], [7], [5, 6]],
      [[0], [3], [1], [2, 4], [7], [5, 6]],
      [[0], [3], [1], [2], [4, 7], [5, 6]],
      [[0, 3], [1, 2], [4, 7], [5, 6]],
      [[0, 3], [1, 2, 4, 7], [5, 6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 7, 4, 1, 2, 5, 6] = out1404) = true) := by decide +kernel

theorem checked1400 : fastSearch 0 11 [0, 3, 1, 2, 7, 4, 6, 5] = out1400 :=
  of_decide_eq_true checkedBatch1400.1

theorem checked1401 : fastSearch 0 11 [3, 0, 2, 1, 7, 4, 6, 5] = out1401 :=
  of_decide_eq_true checkedBatch1400.2.1

theorem checked1402 : fastSearch 0 11 [3, 0, 7, 4, 2, 1, 6, 5] = out1402 :=
  of_decide_eq_true checkedBatch1400.2.2.1

theorem next1403 : fastNext 0 [0, 3, 1, 2, 4, 7, 5, 6] = [[[0], [3], [1, 2, 4], [7], [5], [6]], [[0, 3], [1, 2, 4], [7], [5], [6]], [[0], [3], [1, 2], [4, 7], [5], [6]], [[0], [3], [1], [2, 4, 7], [5], [6]], [[0, 3], [1], [2, 4, 7], [5], [6]], [[0, 3], [1, 2, 4, 7], [5], [6]], [[0], [3], [1, 2], [4], [7], [5, 6]], [[0], [3], [1], [2, 4], [7], [5, 6]], [[0], [3], [1], [2], [4, 7], [5, 6]], [[0, 3], [1, 2], [4, 7], [5, 6]], [[0, 3], [1, 2, 4, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch1400.2.2.2.1

theorem checked1404 : fastSearch 0 10 [0, 3, 7, 4, 1, 2, 5, 6] = out1404 :=
  of_decide_eq_true checkedBatch1400.2.2.2.2

def out1405 : List Schedule := []

def out1406 : List Schedule := []

def out1407 : List Schedule := []

def out1408 : List Schedule := []

def out1409 : List Schedule := []

private theorem checkedBatch1405 :
    (decide (fastSearch 0 10 [3, 0, 7, 4, 1, 2, 5, 6] = out1405) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 4, 1, 7, 5, 2, 6] = out1406) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 1, 7, 4, 5, 2, 6] = out1407) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 1, 7, 4, 2, 6, 5] = out1408) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 1, 4, 7, 6, 5, 2] = out1409) = true) := by decide +kernel

theorem checked1405 : fastSearch 0 10 [3, 0, 7, 4, 1, 2, 5, 6] = out1405 :=
  of_decide_eq_true checkedBatch1405.1

theorem checked1406 : fastSearch 0 10 [0, 3, 4, 1, 7, 5, 2, 6] = out1406 :=
  of_decide_eq_true checkedBatch1405.2.1

theorem checked1407 : fastSearch 0 10 [0, 3, 1, 7, 4, 5, 2, 6] = out1407 :=
  of_decide_eq_true checkedBatch1405.2.2.1

theorem checked1408 : fastSearch 0 10 [0, 3, 1, 7, 4, 2, 6, 5] = out1408 :=
  of_decide_eq_true checkedBatch1405.2.2.2.1

theorem checked1409 : fastSearch 0 10 [0, 3, 1, 4, 7, 6, 5, 2] = out1409 :=
  of_decide_eq_true checkedBatch1405.2.2.2.2

def out1410 : List Schedule := []

def out1411 : List Schedule := []

def out1412 : List Schedule := []

def out1414 : List Schedule := []

private theorem checkedBatch1410 :
    (decide (fastSearch 0 10 [3, 0, 1, 4, 7, 6, 5, 2] = out1410) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 7, 4, 1, 6, 5, 2] = out1411) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 7, 4, 1, 6, 5, 2] = out1412) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 4, 7, 2, 5, 6] = [[[0], [3], [1, 4, 7], [2], [5], [6]],
      [[0, 3], [1, 4, 7], [2], [5], [6]],
      [[0], [3], [1, 4], [7], [2, 5], [6]],
      [[0], [3], [1], [4, 7], [2, 5], [6]],
      [[0], [3], [1, 4], [7], [2], [5, 6]],
      [[0], [3], [1], [4, 7], [2], [5, 6]],
      [[0], [3], [1], [4], [7], [2, 5, 6]],
      [[0, 3], [1], [4], [7], [2, 5, 6]],
      [[0], [3], [1, 4, 7], [2, 5, 6]],
      [[0, 3], [1, 4, 7], [2, 5, 6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 1, 7, 3, 2, 5, 6] = out1414) = true) := by decide +kernel

theorem checked1410 : fastSearch 0 10 [3, 0, 1, 4, 7, 6, 5, 2] = out1410 :=
  of_decide_eq_true checkedBatch1410.1

theorem checked1411 : fastSearch 0 10 [0, 3, 7, 4, 1, 6, 5, 2] = out1411 :=
  of_decide_eq_true checkedBatch1410.2.1

theorem checked1412 : fastSearch 0 10 [3, 0, 7, 4, 1, 6, 5, 2] = out1412 :=
  of_decide_eq_true checkedBatch1410.2.2.1

theorem next1413 : fastNext 0 [0, 3, 1, 4, 7, 2, 5, 6] = [[[0], [3], [1, 4, 7], [2], [5], [6]], [[0, 3], [1, 4, 7], [2], [5], [6]], [[0], [3], [1, 4], [7], [2, 5], [6]], [[0], [3], [1], [4, 7], [2, 5], [6]], [[0], [3], [1, 4], [7], [2], [5, 6]], [[0], [3], [1], [4, 7], [2], [5, 6]], [[0], [3], [1], [4], [7], [2, 5, 6]], [[0, 3], [1], [4], [7], [2, 5, 6]], [[0], [3], [1, 4, 7], [2, 5, 6]], [[0, 3], [1, 4, 7], [2, 5, 6]]] :=
  of_decide_eq_true checkedBatch1410.2.2.2.1

theorem checked1414 : fastSearch 0 10 [0, 4, 1, 7, 3, 2, 5, 6] = out1414 :=
  of_decide_eq_true checkedBatch1410.2.2.2.2

def out1415 : List Schedule := []

def out1416 : List Schedule := []

def out1417 : List Schedule := []

def out1418 : List Schedule := []

def out1419 : List Schedule := []

private theorem checkedBatch1415 :
    (decide (fastSearch 0 10 [0, 4, 1, 3, 7, 5, 2, 6] = out1415) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 4, 7, 3, 5, 2, 6] = out1416) = true) ∧
    (decide (fastSearch 0 10 [4, 1, 0, 7, 3, 5, 2, 6] = out1417) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 1, 3, 7, 2, 6, 5] = out1418) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 4, 7, 3, 2, 6, 5] = out1419) = true) := by decide +kernel

theorem checked1415 : fastSearch 0 10 [0, 4, 1, 3, 7, 5, 2, 6] = out1415 :=
  of_decide_eq_true checkedBatch1415.1

theorem checked1416 : fastSearch 0 10 [0, 1, 4, 7, 3, 5, 2, 6] = out1416 :=
  of_decide_eq_true checkedBatch1415.2.1

theorem checked1417 : fastSearch 0 10 [4, 1, 0, 7, 3, 5, 2, 6] = out1417 :=
  of_decide_eq_true checkedBatch1415.2.2.1

theorem checked1418 : fastSearch 0 10 [0, 4, 1, 3, 7, 2, 6, 5] = out1418 :=
  of_decide_eq_true checkedBatch1415.2.2.2.1

theorem checked1419 : fastSearch 0 10 [0, 1, 4, 7, 3, 2, 6, 5] = out1419 :=
  of_decide_eq_true checkedBatch1415.2.2.2.2

end MarkedDeterminantCoverage0
