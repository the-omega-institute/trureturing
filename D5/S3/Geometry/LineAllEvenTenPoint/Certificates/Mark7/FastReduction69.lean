/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction69
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction69.checked1380
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1380 : List Schedule := []

def out1382 : List Schedule := []

def out1383 : List Schedule := []

def out1384 : List Schedule := []

private theorem checkedBatch1380 :
    (decide (fastSearch 7 11 [4, 2, 0, 3, 1, 6, 7, 5] = out1380) = true) ∧
    (decide (fastNext 7 [0, 2, 4, 3, 1, 6, 5, 7] = [[[0, 2, 4], [3], [1], [6], [5], [7]],
      [[0, 2], [4], [3], [1, 6], [5], [7]],
      [[0], [2, 4], [3], [1, 6], [5], [7]],
      [[0, 2, 4], [3], [1], [6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [2, 6, 0, 3, 4, 1, 5, 7] = out1382) = true) ∧
    (decide (fastSearch 7 10 [2, 6, 0, 3, 1, 5, 4, 7] = out1383) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 6, 3, 5, 4, 1, 7] = out1384) = true) := by decide +kernel

theorem checked1380 : fastSearch 7 11 [4, 2, 0, 3, 1, 6, 7, 5] = out1380 :=
  of_decide_eq_true checkedBatch1380.1

theorem next1381 : fastNext 7 [0, 2, 4, 3, 1, 6, 5, 7] = [[[0, 2, 4], [3], [1], [6], [5], [7]], [[0, 2], [4], [3], [1, 6], [5], [7]], [[0], [2, 4], [3], [1, 6], [5], [7]], [[0, 2, 4], [3], [1], [6], [5, 7]]] :=
  of_decide_eq_true checkedBatch1380.2.1

theorem checked1382 : fastSearch 7 10 [2, 6, 0, 3, 4, 1, 5, 7] = out1382 :=
  of_decide_eq_true checkedBatch1380.2.2.1

theorem checked1383 : fastSearch 7 10 [2, 6, 0, 3, 1, 5, 4, 7] = out1383 :=
  of_decide_eq_true checkedBatch1380.2.2.2.1

theorem checked1384 : fastSearch 7 10 [2, 0, 6, 3, 5, 4, 1, 7] = out1384 :=
  of_decide_eq_true checkedBatch1380.2.2.2.2

def out1385 : List Schedule := []

def out1387 : List Schedule := []

def out1388 : List Schedule := []

def out1389 : List Schedule := []

private theorem checkedBatch1385 :
    (decide (fastSearch 7 10 [2, 6, 0, 3, 7, 5, 4, 1] = out1385) = true) ∧
    (decide (fastNext 7 [2, 0, 6, 3, 1, 4, 5, 7] = [[[2], [0, 6], [3], [1, 4], [5], [7]],
      [[2], [0, 6], [3], [1], [4, 5], [7]],
      [[2], [0], [6], [3], [1, 4, 5], [7]],
      [[2], [0, 6], [3], [1, 4, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 1, 6, 3, 5, 4, 7] = out1387) = true) ∧
    (decide (fastSearch 7 11 [2, 3, 1, 0, 6, 4, 7, 5] = out1388) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 6, 3, 1, 4, 7, 5] = out1389) = true) := by decide +kernel

theorem checked1385 : fastSearch 7 10 [2, 6, 0, 3, 7, 5, 4, 1] = out1385 :=
  of_decide_eq_true checkedBatch1385.1

theorem next1386 : fastNext 7 [2, 0, 6, 3, 1, 4, 5, 7] = [[[2], [0, 6], [3], [1, 4], [5], [7]], [[2], [0, 6], [3], [1], [4, 5], [7]], [[2], [0], [6], [3], [1, 4, 5], [7]], [[2], [0, 6], [3], [1, 4, 5, 7]]] :=
  of_decide_eq_true checkedBatch1385.2.1

theorem checked1387 : fastSearch 7 11 [2, 0, 1, 6, 3, 5, 4, 7] = out1387 :=
  of_decide_eq_true checkedBatch1385.2.2.1

theorem checked1388 : fastSearch 7 11 [2, 3, 1, 0, 6, 4, 7, 5] = out1388 :=
  of_decide_eq_true checkedBatch1385.2.2.2.1

theorem checked1389 : fastSearch 7 11 [2, 0, 6, 3, 1, 4, 7, 5] = out1389 :=
  of_decide_eq_true checkedBatch1385.2.2.2.2

def out1390 : List Schedule := []

def out1391 : List Schedule := []

def out1392 : List Schedule := []

def out1393 : List Schedule := []

private theorem checkedBatch1390 :
    (decide (fastSearch 7 11 [2, 6, 3, 1, 0, 4, 7, 5] = out1390) = true) ∧
    (decide (fastSearch 7 11 [2, 3, 1, 0, 6, 7, 5, 4] = out1391) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 6, 3, 1, 7, 5, 4] = out1392) = true) ∧
    (decide (fastSearch 7 11 [2, 6, 3, 1, 0, 7, 5, 4] = out1393) = true) ∧
    (decide (fastNext 7 [2, 0, 1, 3, 6, 4, 5, 7] = [[[2], [0, 1, 3], [6], [4], [5], [7]],
      [[2], [0, 1], [3, 6], [4], [5], [7]],
      [[2], [0], [1, 3, 6], [4], [5], [7]],
      [[2], [0, 1], [3], [6], [4, 5], [7]],
      [[2], [0], [1, 3], [6], [4, 5], [7]],
      [[2], [0], [1], [3, 6], [4, 5], [7]],
      [[2], [0, 1, 3], [6], [4], [5, 7]],
      [[2], [0], [1, 3, 6], [4], [5, 7]],
      [[2], [0, 1, 3, 6], [4], [5, 7]],
      [[2], [0, 1, 3], [6], [4, 5, 7]],
      [[2], [0, 1], [3, 6], [4, 5, 7]],
      [[2], [0], [1, 3, 6], [4, 5, 7]],
      [[2], [0, 1, 3, 6], [4, 5, 7]]]) = true) := by decide +kernel

theorem checked1390 : fastSearch 7 11 [2, 6, 3, 1, 0, 4, 7, 5] = out1390 :=
  of_decide_eq_true checkedBatch1390.1

theorem checked1391 : fastSearch 7 11 [2, 3, 1, 0, 6, 7, 5, 4] = out1391 :=
  of_decide_eq_true checkedBatch1390.2.1

theorem checked1392 : fastSearch 7 11 [2, 0, 6, 3, 1, 7, 5, 4] = out1392 :=
  of_decide_eq_true checkedBatch1390.2.2.1

theorem checked1393 : fastSearch 7 11 [2, 6, 3, 1, 0, 7, 5, 4] = out1393 :=
  of_decide_eq_true checkedBatch1390.2.2.2.1

theorem next1394 : fastNext 7 [2, 0, 1, 3, 6, 4, 5, 7] = [[[2], [0, 1, 3], [6], [4], [5], [7]], [[2], [0, 1], [3, 6], [4], [5], [7]], [[2], [0], [1, 3, 6], [4], [5], [7]], [[2], [0, 1], [3], [6], [4, 5], [7]], [[2], [0], [1, 3], [6], [4, 5], [7]], [[2], [0], [1], [3, 6], [4, 5], [7]], [[2], [0, 1, 3], [6], [4], [5, 7]], [[2], [0], [1, 3, 6], [4], [5, 7]], [[2], [0, 1, 3, 6], [4], [5, 7]], [[2], [0, 1, 3], [6], [4, 5, 7]], [[2], [0, 1], [3, 6], [4, 5, 7]], [[2], [0], [1, 3, 6], [4, 5, 7]], [[2], [0, 1, 3, 6], [4, 5, 7]]] :=
  of_decide_eq_true checkedBatch1390.2.2.2.2

def out1395 : List Schedule := []

def out1396 : List Schedule := []

def out1397 : List Schedule := []

def out1398 : List Schedule := []

def out1399 : List Schedule := []

private theorem checkedBatch1395 :
    (decide (fastSearch 7 10 [2, 6, 3, 0, 1, 4, 5, 7] = out1395) = true) ∧
    (decide (fastSearch 7 10 [2, 3, 0, 6, 4, 1, 5, 7] = out1396) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 6, 3, 4, 1, 5, 7] = out1397) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 6, 3, 1, 5, 4, 7] = out1398) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 3, 6, 5, 4, 1, 7] = out1399) = true) := by decide +kernel

theorem checked1395 : fastSearch 7 10 [2, 6, 3, 0, 1, 4, 5, 7] = out1395 :=
  of_decide_eq_true checkedBatch1395.1

theorem checked1396 : fastSearch 7 10 [2, 3, 0, 6, 4, 1, 5, 7] = out1396 :=
  of_decide_eq_true checkedBatch1395.2.1

theorem checked1397 : fastSearch 7 10 [2, 0, 6, 3, 4, 1, 5, 7] = out1397 :=
  of_decide_eq_true checkedBatch1395.2.2.1

theorem checked1398 : fastSearch 7 10 [2, 0, 6, 3, 1, 5, 4, 7] = out1398 :=
  of_decide_eq_true checkedBatch1395.2.2.2.1

theorem checked1399 : fastSearch 7 10 [2, 0, 3, 6, 5, 4, 1, 7] = out1399 :=
  of_decide_eq_true checkedBatch1395.2.2.2.2

end MarkedDeterminantCoverage7
