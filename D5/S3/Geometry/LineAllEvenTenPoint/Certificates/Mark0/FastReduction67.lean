/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction67
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction67.checked1340
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1340 : List Schedule := []

def out1341 : List Schedule := []

def out1343 : List Schedule := []

def out1344 : List Schedule := []

private theorem checkedBatch1340 :
    (decide (fastSearch 0 12 [0, 2, 7, 5, 4, 3, 1, 6] = out1340) = true) ∧
    (decide (fastSearch 0 12 [2, 0, 7, 5, 4, 3, 1, 6] = out1341) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 3, 4, 5, 7, 6] = [[[0], [2], [1, 3, 4], [5], [7], [6]],
      [[0, 2], [1, 3, 4], [5], [7], [6]],
      [[0], [2], [1, 3], [4, 5], [7], [6]],
      [[0], [2], [1], [3, 4, 5], [7], [6]],
      [[0, 2], [1], [3, 4, 5], [7], [6]],
      [[0, 2], [1, 3, 4, 5], [7], [6]],
      [[0], [2], [1, 3], [4], [5, 7], [6]],
      [[0], [2], [1], [3, 4], [5, 7], [6]],
      [[0], [2], [1], [3], [4, 5, 7], [6]],
      [[0, 2], [1], [3], [4, 5, 7], [6]],
      [[0, 2], [1], [3, 4, 5, 7], [6]],
      [[0], [2], [1, 3, 4, 5, 7], [6]],
      [[0, 2], [1, 3, 4, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 3, 5, 1, 2, 7, 6] = out1343) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 3, 1, 5, 7, 2, 6] = out1344) = true) := by decide +kernel

theorem checked1340 : fastSearch 0 12 [0, 2, 7, 5, 4, 3, 1, 6] = out1340 :=
  of_decide_eq_true checkedBatch1340.1

theorem checked1341 : fastSearch 0 12 [2, 0, 7, 5, 4, 3, 1, 6] = out1341 :=
  of_decide_eq_true checkedBatch1340.2.1

theorem next1342 : fastNext 0 [0, 2, 1, 3, 4, 5, 7, 6] = [[[0], [2], [1, 3, 4], [5], [7], [6]], [[0, 2], [1, 3, 4], [5], [7], [6]], [[0], [2], [1, 3], [4, 5], [7], [6]], [[0], [2], [1], [3, 4, 5], [7], [6]], [[0, 2], [1], [3, 4, 5], [7], [6]], [[0, 2], [1, 3, 4, 5], [7], [6]], [[0], [2], [1, 3], [4], [5, 7], [6]], [[0], [2], [1], [3, 4], [5, 7], [6]], [[0], [2], [1], [3], [4, 5, 7], [6]], [[0, 2], [1], [3], [4, 5, 7], [6]], [[0, 2], [1], [3, 4, 5, 7], [6]], [[0], [2], [1, 3, 4, 5, 7], [6]], [[0, 2], [1, 3, 4, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch1340.2.2.1

theorem checked1343 : fastSearch 0 10 [0, 4, 3, 5, 1, 2, 7, 6] = out1343 :=
  of_decide_eq_true checkedBatch1340.2.2.2.1

theorem checked1344 : fastSearch 0 10 [0, 4, 3, 1, 5, 7, 2, 6] = out1344 :=
  of_decide_eq_true checkedBatch1340.2.2.2.2

def out1345 : List Schedule := []

def out1346 : List Schedule := []

def out1347 : List Schedule := []

def out1348 : List Schedule := []

def out1349 : List Schedule := []

private theorem checkedBatch1345 :
    (decide (fastSearch 0 9 [0, 5, 4, 3, 1, 7, 2, 6] = out1345) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 3, 5, 7, 1, 2, 6] = out1346) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 5, 4, 7, 1, 2, 6] = out1347) = true) ∧
    (decide (fastSearch 0 9 [5, 4, 3, 0, 7, 1, 2, 6] = out1348) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 3, 5, 1, 7, 6, 2] = out1349) = true) := by decide +kernel

theorem checked1345 : fastSearch 0 9 [0, 5, 4, 3, 1, 7, 2, 6] = out1345 :=
  of_decide_eq_true checkedBatch1345.1

theorem checked1346 : fastSearch 0 9 [0, 4, 3, 5, 7, 1, 2, 6] = out1346 :=
  of_decide_eq_true checkedBatch1345.2.1

theorem checked1347 : fastSearch 0 9 [0, 3, 5, 4, 7, 1, 2, 6] = out1347 :=
  of_decide_eq_true checkedBatch1345.2.2.1

theorem checked1348 : fastSearch 0 9 [5, 4, 3, 0, 7, 1, 2, 6] = out1348 :=
  of_decide_eq_true checkedBatch1345.2.2.2.1

theorem checked1349 : fastSearch 0 9 [0, 4, 3, 5, 1, 7, 6, 2] = out1349 :=
  of_decide_eq_true checkedBatch1345.2.2.2.2

def out1350 : List Schedule := []

def out1351 : List Schedule := []

def out1352 : List Schedule := []

def out1353 : List Schedule := []

def out1354 : List Schedule := []

private theorem checkedBatch1350 :
    (decide (fastSearch 0 9 [5, 4, 3, 0, 1, 7, 6, 2] = out1350) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 4, 5, 7, 1, 6, 2] = out1351) = true) ∧
    (decide (fastSearch 0 9 [4, 3, 0, 5, 7, 1, 6, 2] = out1352) = true) ∧
    (decide (fastSearch 0 9 [3, 0, 5, 4, 7, 1, 6, 2] = out1353) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 4, 3, 7, 1, 6, 2] = out1354) = true) := by decide +kernel

theorem checked1350 : fastSearch 0 9 [5, 4, 3, 0, 1, 7, 6, 2] = out1350 :=
  of_decide_eq_true checkedBatch1350.1

theorem checked1351 : fastSearch 0 9 [0, 3, 4, 5, 7, 1, 6, 2] = out1351 :=
  of_decide_eq_true checkedBatch1350.2.1

theorem checked1352 : fastSearch 0 9 [4, 3, 0, 5, 7, 1, 6, 2] = out1352 :=
  of_decide_eq_true checkedBatch1350.2.2.1

theorem checked1353 : fastSearch 0 9 [3, 0, 5, 4, 7, 1, 6, 2] = out1353 :=
  of_decide_eq_true checkedBatch1350.2.2.2.1

theorem checked1354 : fastSearch 0 9 [0, 5, 4, 3, 7, 1, 6, 2] = out1354 :=
  of_decide_eq_true checkedBatch1350.2.2.2.2

def out1355 : List Schedule := []

def out1357 : List Schedule := []

def out1359 : List Schedule := []

private theorem checkedBatch1355 :
    (decide (fastSearch 0 9 [5, 4, 3, 0, 7, 1, 6, 2] = out1355) = true) ∧
    (decide (fastNext 0 [0, 3, 4, 5, 1, 7, 2, 6] = [[[0], [3, 4, 5], [1], [7], [2], [6]],
      [[0], [3, 4], [5], [1, 7], [2], [6]],
      [[0], [3], [4, 5], [1, 7], [2], [6]],
      [[0, 3, 4, 5], [1, 7], [2], [6]],
      [[0], [3, 4], [5], [1], [7], [2, 6]],
      [[0], [3], [4, 5], [1], [7], [2, 6]],
      [[0, 3, 4, 5], [1], [7], [2, 6]],
      [[0], [3], [4], [5], [1, 7], [2, 6]],
      [[0, 3, 4], [5], [1, 7], [2, 6]],
      [[0, 3], [4, 5], [1, 7], [2, 6]],
      [[0], [3, 4, 5], [1, 7], [2, 6]],
      [[0, 3, 4, 5], [1, 7], [2, 6]]]) = true) ∧
    (decide (fastSearch 0 10 [4, 3, 0, 5, 1, 7, 2, 6] = out1357) = true) ∧
    (decide (fastNext 0 [0, 3, 4, 1, 5, 2, 7, 6] = [[[0], [3, 4], [1, 5], [2], [7], [6]],
      [[0], [3, 4], [1], [5], [2, 7], [6]],
      [[0], [3], [4], [1, 5], [2, 7], [6]],
      [[0, 3, 4], [1, 5], [2, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 3, 2, 1, 7, 5, 6] = out1359) = true) := by decide +kernel

theorem checked1355 : fastSearch 0 9 [5, 4, 3, 0, 7, 1, 6, 2] = out1355 :=
  of_decide_eq_true checkedBatch1355.1

theorem next1356 : fastNext 0 [0, 3, 4, 5, 1, 7, 2, 6] = [[[0], [3, 4, 5], [1], [7], [2], [6]], [[0], [3, 4], [5], [1, 7], [2], [6]], [[0], [3], [4, 5], [1, 7], [2], [6]], [[0, 3, 4, 5], [1, 7], [2], [6]], [[0], [3, 4], [5], [1], [7], [2, 6]], [[0], [3], [4, 5], [1], [7], [2, 6]], [[0, 3, 4, 5], [1], [7], [2, 6]], [[0], [3], [4], [5], [1, 7], [2, 6]], [[0, 3, 4], [5], [1, 7], [2, 6]], [[0, 3], [4, 5], [1, 7], [2, 6]], [[0], [3, 4, 5], [1, 7], [2, 6]], [[0, 3, 4, 5], [1, 7], [2, 6]]] :=
  of_decide_eq_true checkedBatch1355.2.1

theorem checked1357 : fastSearch 0 10 [4, 3, 0, 5, 1, 7, 2, 6] = out1357 :=
  of_decide_eq_true checkedBatch1355.2.2.1

theorem next1358 : fastNext 0 [0, 3, 4, 1, 5, 2, 7, 6] = [[[0], [3, 4], [1, 5], [2], [7], [6]], [[0], [3, 4], [1], [5], [2, 7], [6]], [[0], [3], [4], [1, 5], [2, 7], [6]], [[0, 3, 4], [1, 5], [2, 7], [6]]] :=
  of_decide_eq_true checkedBatch1355.2.2.2.1

theorem checked1359 : fastSearch 0 10 [0, 4, 3, 2, 1, 7, 5, 6] = out1359 :=
  of_decide_eq_true checkedBatch1355.2.2.2.2

end MarkedDeterminantCoverage0
