/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction69
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction69.checked1380
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1380 : List Schedule := []

def out1381 : List Schedule := []

def out1382 : List Schedule := []

def out1383 : List Schedule := []

def out1384 : List Schedule := []

private theorem checkedBatch1380 :
    (decide (fastSearch 0 10 [5, 1, 0, 7, 4, 3, 2, 6] = out1380) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 1, 3, 4, 7, 6, 2] = out1381) = true) ∧
    (decide (fastSearch 0 10 [5, 1, 0, 4, 3, 7, 6, 2] = out1382) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 5, 3, 7, 4, 6, 2] = out1383) = true) ∧
    (decide (fastSearch 0 10 [5, 1, 0, 3, 7, 4, 6, 2] = out1384) = true) := by decide +kernel

theorem checked1380 : fastSearch 0 10 [5, 1, 0, 7, 4, 3, 2, 6] = out1380 :=
  of_decide_eq_true checkedBatch1380.1

theorem checked1381 : fastSearch 0 10 [0, 5, 1, 3, 4, 7, 6, 2] = out1381 :=
  of_decide_eq_true checkedBatch1380.2.1

theorem checked1382 : fastSearch 0 10 [5, 1, 0, 4, 3, 7, 6, 2] = out1382 :=
  of_decide_eq_true checkedBatch1380.2.2.1

theorem checked1383 : fastSearch 0 10 [0, 1, 5, 3, 7, 4, 6, 2] = out1383 :=
  of_decide_eq_true checkedBatch1380.2.2.2.1

theorem checked1384 : fastSearch 0 10 [5, 1, 0, 3, 7, 4, 6, 2] = out1384 :=
  of_decide_eq_true checkedBatch1380.2.2.2.2

def out1385 : List Schedule := []

def out1386 : List Schedule := []

def out1388 : List Schedule := []

private theorem checkedBatch1385 :
    (decide (fastSearch 0 10 [0, 5, 1, 7, 4, 3, 6, 2] = out1385) = true) ∧
    (decide (fastSearch 0 10 [5, 1, 0, 7, 4, 3, 6, 2] = out1386) = true) ∧
    (decide (fastNext 0 [0, 1, 5, 3, 4, 7, 2, 6] = [[[0], [1, 5], [3, 4], [7], [2], [6]],
      [[0], [1, 5], [3], [4, 7], [2], [6]],
      [[0], [1], [5], [3, 4, 7], [2], [6]],
      [[0, 1], [5], [3, 4, 7], [2], [6]],
      [[0, 1, 5], [3, 4, 7], [2], [6]],
      [[0], [1, 5], [3], [4], [7], [2, 6]],
      [[0], [1], [5], [3, 4], [7], [2, 6]],
      [[0, 1, 5], [3, 4], [7], [2, 6]],
      [[0], [1], [5], [3], [4, 7], [2, 6]],
      [[0, 1, 5], [3], [4, 7], [2, 6]],
      [[0], [1, 5], [3, 4, 7], [2, 6]],
      [[0, 1, 5], [3, 4, 7], [2, 6]]]) = true) ∧
    (decide (fastSearch 0 11 [5, 3, 1, 0, 4, 7, 2, 6] = out1388) = true) ∧
    (decide (fastNext 0 [0, 1, 3, 5, 4, 2, 7, 6] = [[[0], [1, 3, 5], [4], [2], [7], [6]],
      [[0], [1, 3], [5], [4], [2, 7], [6]],
      [[0], [1], [3, 5], [4], [2, 7], [6]],
      [[0, 1, 3, 5], [4], [2, 7], [6]]]) = true) := by decide +kernel

theorem checked1385 : fastSearch 0 10 [0, 5, 1, 7, 4, 3, 6, 2] = out1385 :=
  of_decide_eq_true checkedBatch1385.1

theorem checked1386 : fastSearch 0 10 [5, 1, 0, 7, 4, 3, 6, 2] = out1386 :=
  of_decide_eq_true checkedBatch1385.2.1

theorem next1387 : fastNext 0 [0, 1, 5, 3, 4, 7, 2, 6] = [[[0], [1, 5], [3, 4], [7], [2], [6]], [[0], [1, 5], [3], [4, 7], [2], [6]], [[0], [1], [5], [3, 4, 7], [2], [6]], [[0, 1], [5], [3, 4, 7], [2], [6]], [[0, 1, 5], [3, 4, 7], [2], [6]], [[0], [1, 5], [3], [4], [7], [2, 6]], [[0], [1], [5], [3, 4], [7], [2, 6]], [[0, 1, 5], [3, 4], [7], [2, 6]], [[0], [1], [5], [3], [4, 7], [2, 6]], [[0, 1, 5], [3], [4, 7], [2, 6]], [[0], [1, 5], [3, 4, 7], [2, 6]], [[0, 1, 5], [3, 4, 7], [2, 6]]] :=
  of_decide_eq_true checkedBatch1385.2.2.1

theorem checked1388 : fastSearch 0 11 [5, 3, 1, 0, 4, 7, 2, 6] = out1388 :=
  of_decide_eq_true checkedBatch1385.2.2.2.1

theorem next1389 : fastNext 0 [0, 1, 3, 5, 4, 2, 7, 6] = [[[0], [1, 3, 5], [4], [2], [7], [6]], [[0], [1, 3], [5], [4], [2, 7], [6]], [[0], [1], [3, 5], [4], [2, 7], [6]], [[0, 1, 3, 5], [4], [2, 7], [6]]] :=
  of_decide_eq_true checkedBatch1385.2.2.2.2

def out1390 : List Schedule := []

def out1391 : List Schedule := []

def out1392 : List Schedule := []

def out1393 : List Schedule := []

def out1394 : List Schedule := []

private theorem checkedBatch1390 :
    (decide (fastSearch 0 12 [1, 0, 3, 5, 4, 2, 7, 6] = out1390) = true) ∧
    (decide (fastSearch 0 12 [3, 1, 0, 5, 4, 2, 7, 6] = out1391) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 4, 2, 1, 7, 5, 6] = out1392) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 7, 1, 4, 5, 2, 6] = out1393) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 7, 1, 4, 2, 6, 5] = out1394) = true) := by decide +kernel

theorem checked1390 : fastSearch 0 12 [1, 0, 3, 5, 4, 2, 7, 6] = out1390 :=
  of_decide_eq_true checkedBatch1390.1

theorem checked1391 : fastSearch 0 12 [3, 1, 0, 5, 4, 2, 7, 6] = out1391 :=
  of_decide_eq_true checkedBatch1390.2.1

theorem checked1392 : fastSearch 0 11 [3, 0, 4, 2, 1, 7, 5, 6] = out1392 :=
  of_decide_eq_true checkedBatch1390.2.2.1

theorem checked1393 : fastSearch 0 10 [0, 3, 7, 1, 4, 5, 2, 6] = out1393 :=
  of_decide_eq_true checkedBatch1390.2.2.2.1

theorem checked1394 : fastSearch 0 10 [0, 3, 7, 1, 4, 2, 6, 5] = out1394 :=
  of_decide_eq_true checkedBatch1390.2.2.2.2

def out1395 : List Schedule := []

def out1396 : List Schedule := []

def out1398 : List Schedule := []

def out1399 : List Schedule := []

private theorem checkedBatch1395 :
    (decide (fastSearch 0 10 [0, 3, 1, 7, 4, 6, 5, 2] = out1395) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 1, 7, 4, 6, 5, 2] = out1396) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 7, 4, 2, 5, 6] = [[[0], [3], [1, 7], [4], [2, 5], [6]],
      [[0], [3], [1, 7], [4], [2], [5, 6]],
      [[0], [3], [1], [7], [4], [2, 5, 6]],
      [[0, 3], [1], [7], [4], [2, 5, 6]]]) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 1, 7, 4, 2, 5, 6] = out1398) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 7, 4, 2, 1, 5, 6] = out1399) = true) := by decide +kernel

theorem checked1395 : fastSearch 0 10 [0, 3, 1, 7, 4, 6, 5, 2] = out1395 :=
  of_decide_eq_true checkedBatch1395.1

theorem checked1396 : fastSearch 0 10 [3, 0, 1, 7, 4, 6, 5, 2] = out1396 :=
  of_decide_eq_true checkedBatch1395.2.1

theorem next1397 : fastNext 0 [0, 3, 1, 7, 4, 2, 5, 6] = [[[0], [3], [1, 7], [4], [2, 5], [6]], [[0], [3], [1, 7], [4], [2], [5, 6]], [[0], [3], [1], [7], [4], [2, 5, 6]], [[0, 3], [1], [7], [4], [2, 5, 6]]] :=
  of_decide_eq_true checkedBatch1395.2.2.1

theorem checked1398 : fastSearch 0 11 [3, 0, 1, 7, 4, 2, 5, 6] = out1398 :=
  of_decide_eq_true checkedBatch1395.2.2.2.1

theorem checked1399 : fastSearch 0 11 [3, 0, 7, 4, 2, 1, 5, 6] = out1399 :=
  of_decide_eq_true checkedBatch1395.2.2.2.2

end MarkedDeterminantCoverage0
