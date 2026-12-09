/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction70
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction70.checked1400
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1400 : List Schedule := []

def out1401 : List Schedule := []

def out1402 : List Schedule := []

def out1403 : List Schedule := []

def out1404 : List Schedule := []

private theorem checkedBatch1400 :
    (decide (fastSearch 7 10 [2, 6, 3, 0, 5, 4, 1, 7] = out1400) = true) ∧
    (decide (fastSearch 7 10 [2, 6, 3, 0, 1, 4, 7, 5] = out1401) = true) ∧
    (decide (fastSearch 7 10 [2, 6, 3, 0, 1, 7, 5, 4] = out1402) = true) ∧
    (decide (fastSearch 7 10 [2, 3, 0, 6, 7, 5, 4, 1] = out1403) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 6, 3, 7, 5, 4, 1] = out1404) = true) := by decide +kernel

theorem checked1400 : fastSearch 7 10 [2, 6, 3, 0, 5, 4, 1, 7] = out1400 :=
  of_decide_eq_true checkedBatch1400.1

theorem checked1401 : fastSearch 7 10 [2, 6, 3, 0, 1, 4, 7, 5] = out1401 :=
  of_decide_eq_true checkedBatch1400.2.1

theorem checked1402 : fastSearch 7 10 [2, 6, 3, 0, 1, 7, 5, 4] = out1402 :=
  of_decide_eq_true checkedBatch1400.2.2.1

theorem checked1403 : fastSearch 7 10 [2, 3, 0, 6, 7, 5, 4, 1] = out1403 :=
  of_decide_eq_true checkedBatch1400.2.2.2.1

theorem checked1404 : fastSearch 7 10 [2, 0, 6, 3, 7, 5, 4, 1] = out1404 :=
  of_decide_eq_true checkedBatch1400.2.2.2.2

def out1405 : List Schedule := []

def out1407 : List Schedule := []

def out1408 : List Schedule := []

def out1409 : List Schedule := []

private theorem checkedBatch1405 :
    (decide (fastSearch 7 10 [2, 6, 3, 0, 7, 5, 4, 1] = out1405) = true) ∧
    (decide (fastNext 7 [2, 0, 3, 6, 1, 4, 5, 7] = [[[2], [0, 3, 6], [1], [4], [5], [7]],
      [[2], [0, 3], [6], [1, 4], [5], [7]],
      [[2], [0], [3, 6], [1, 4], [5], [7]],
      [[2], [0, 3], [6], [1], [4, 5], [7]],
      [[2], [0], [3, 6], [1], [4, 5], [7]],
      [[2], [0], [3], [6], [1, 4, 5], [7]],
      [[2], [0, 3, 6], [1, 4, 5], [7]],
      [[2], [0, 3, 6], [1], [4], [5, 7]],
      [[2], [0, 3, 6], [1], [4, 5, 7]],
      [[2], [0, 3], [6], [1, 4, 5, 7]],
      [[2], [0], [3, 6], [1, 4, 5, 7]],
      [[2], [0, 3, 6], [1, 4, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 6, 2, 1, 4, 5, 7] = out1407) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 2, 6, 4, 1, 5, 7] = out1408) = true) ∧
    (decide (fastSearch 7 10 [0, 3, 6, 2, 4, 1, 5, 7] = out1409) = true) := by decide +kernel

theorem checked1405 : fastSearch 7 10 [2, 6, 3, 0, 7, 5, 4, 1] = out1405 :=
  of_decide_eq_true checkedBatch1405.1

theorem next1406 : fastNext 7 [2, 0, 3, 6, 1, 4, 5, 7] = [[[2], [0, 3, 6], [1], [4], [5], [7]], [[2], [0, 3], [6], [1, 4], [5], [7]], [[2], [0], [3, 6], [1, 4], [5], [7]], [[2], [0, 3], [6], [1], [4, 5], [7]], [[2], [0], [3, 6], [1], [4, 5], [7]], [[2], [0], [3], [6], [1, 4, 5], [7]], [[2], [0, 3, 6], [1, 4, 5], [7]], [[2], [0, 3, 6], [1], [4], [5, 7]], [[2], [0, 3, 6], [1], [4, 5, 7]], [[2], [0, 3], [6], [1, 4, 5, 7]], [[2], [0], [3, 6], [1, 4, 5, 7]], [[2], [0, 3, 6], [1, 4, 5, 7]]] :=
  of_decide_eq_true checkedBatch1405.2.1

theorem checked1407 : fastSearch 7 10 [3, 0, 6, 2, 1, 4, 5, 7] = out1407 :=
  of_decide_eq_true checkedBatch1405.2.2.1

theorem checked1408 : fastSearch 7 10 [3, 0, 2, 6, 4, 1, 5, 7] = out1408 :=
  of_decide_eq_true checkedBatch1405.2.2.2.1

theorem checked1409 : fastSearch 7 10 [0, 3, 6, 2, 4, 1, 5, 7] = out1409 :=
  of_decide_eq_true checkedBatch1405.2.2.2.2

def out1410 : List Schedule := []

def out1411 : List Schedule := []

def out1412 : List Schedule := []

def out1413 : List Schedule := []

def out1414 : List Schedule := []

private theorem checkedBatch1410 :
    (decide (fastSearch 7 10 [3, 0, 2, 6, 1, 5, 4, 7] = out1410) = true) ∧
    (decide (fastSearch 7 10 [0, 3, 6, 2, 1, 5, 4, 7] = out1411) = true) ∧
    (decide (fastSearch 7 10 [0, 3, 2, 6, 5, 4, 1, 7] = out1412) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 6, 2, 5, 4, 1, 7] = out1413) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 6, 2, 4, 1, 7, 5] = out1414) = true) := by decide +kernel

theorem checked1410 : fastSearch 7 10 [3, 0, 2, 6, 1, 5, 4, 7] = out1410 :=
  of_decide_eq_true checkedBatch1410.1

theorem checked1411 : fastSearch 7 10 [0, 3, 6, 2, 1, 5, 4, 7] = out1411 :=
  of_decide_eq_true checkedBatch1410.2.1

theorem checked1412 : fastSearch 7 10 [0, 3, 2, 6, 5, 4, 1, 7] = out1412 :=
  of_decide_eq_true checkedBatch1410.2.2.1

theorem checked1413 : fastSearch 7 10 [3, 0, 6, 2, 5, 4, 1, 7] = out1413 :=
  of_decide_eq_true checkedBatch1410.2.2.2.1

theorem checked1414 : fastSearch 7 10 [3, 0, 6, 2, 4, 1, 7, 5] = out1414 :=
  of_decide_eq_true checkedBatch1410.2.2.2.2

def out1415 : List Schedule := []

def out1416 : List Schedule := []

def out1417 : List Schedule := []

def out1418 : List Schedule := []

private theorem checkedBatch1415 :
    (decide (fastSearch 7 10 [3, 0, 6, 2, 1, 7, 5, 4] = out1415) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 2, 6, 7, 5, 4, 1] = out1416) = true) ∧
    (decide (fastSearch 7 10 [0, 3, 6, 2, 7, 5, 4, 1] = out1417) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 6, 2, 7, 5, 4, 1] = out1418) = true) ∧
    (decide (fastNext 7 [0, 3, 2, 6, 1, 4, 5, 7] = [[[0, 3], [2, 6], [1], [4], [5], [7]],
      [[0, 3], [2], [6], [1, 4], [5], [7]],
      [[0], [3], [2, 6], [1, 4], [5], [7]],
      [[0, 3], [2], [6], [1], [4, 5], [7]],
      [[0], [3], [2, 6], [1], [4, 5], [7]],
      [[0], [3], [2], [6], [1, 4, 5], [7]],
      [[0, 3], [2, 6], [1, 4, 5], [7]],
      [[0, 3], [2, 6], [1, 4], [5, 7]],
      [[0, 3], [2, 6], [1], [4, 5, 7]],
      [[0, 3], [2], [6], [1, 4, 5, 7]],
      [[0], [3], [2, 6], [1, 4, 5, 7]],
      [[0, 3], [2, 6], [1, 4, 5, 7]]]) = true) := by decide +kernel

theorem checked1415 : fastSearch 7 10 [3, 0, 6, 2, 1, 7, 5, 4] = out1415 :=
  of_decide_eq_true checkedBatch1415.1

theorem checked1416 : fastSearch 7 10 [3, 0, 2, 6, 7, 5, 4, 1] = out1416 :=
  of_decide_eq_true checkedBatch1415.2.1

theorem checked1417 : fastSearch 7 10 [0, 3, 6, 2, 7, 5, 4, 1] = out1417 :=
  of_decide_eq_true checkedBatch1415.2.2.1

theorem checked1418 : fastSearch 7 10 [3, 0, 6, 2, 7, 5, 4, 1] = out1418 :=
  of_decide_eq_true checkedBatch1415.2.2.2.1

theorem next1419 : fastNext 7 [0, 3, 2, 6, 1, 4, 5, 7] = [[[0, 3], [2, 6], [1], [4], [5], [7]], [[0, 3], [2], [6], [1, 4], [5], [7]], [[0], [3], [2, 6], [1, 4], [5], [7]], [[0, 3], [2], [6], [1], [4, 5], [7]], [[0], [3], [2, 6], [1], [4, 5], [7]], [[0], [3], [2], [6], [1, 4, 5], [7]], [[0, 3], [2, 6], [1, 4, 5], [7]], [[0, 3], [2, 6], [1, 4], [5, 7]], [[0, 3], [2, 6], [1], [4, 5, 7]], [[0, 3], [2], [6], [1, 4, 5, 7]], [[0], [3], [2, 6], [1, 4, 5, 7]], [[0, 3], [2, 6], [1, 4, 5, 7]]] :=
  of_decide_eq_true checkedBatch1415.2.2.2.2

end MarkedDeterminantCoverage7
