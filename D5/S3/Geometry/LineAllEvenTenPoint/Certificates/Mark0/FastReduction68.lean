/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction68
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction68.checked1360
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1360 : List Schedule := []

def out1361 : List Schedule := []

def out1362 : List Schedule := []

def out1363 : List Schedule := []

def out1364 : List Schedule := []

private theorem checkedBatch1360 :
    (decide (fastSearch 0 10 [0, 4, 3, 1, 7, 2, 5, 6] = out1360) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 4, 7, 2, 1, 5, 6] = out1361) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 4, 7, 2, 1, 5, 6] = out1362) = true) ∧
    (decide (fastSearch 0 10 [4, 3, 0, 7, 2, 1, 5, 6] = out1363) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 4, 1, 7, 2, 6, 5] = out1364) = true) := by decide +kernel

theorem checked1360 : fastSearch 0 10 [0, 4, 3, 1, 7, 2, 5, 6] = out1360 :=
  of_decide_eq_true checkedBatch1360.1

theorem checked1361 : fastSearch 0 10 [0, 3, 4, 7, 2, 1, 5, 6] = out1361 :=
  of_decide_eq_true checkedBatch1360.2.1

theorem checked1362 : fastSearch 0 10 [3, 0, 4, 7, 2, 1, 5, 6] = out1362 :=
  of_decide_eq_true checkedBatch1360.2.2.1

theorem checked1363 : fastSearch 0 10 [4, 3, 0, 7, 2, 1, 5, 6] = out1363 :=
  of_decide_eq_true checkedBatch1360.2.2.2.1

theorem checked1364 : fastSearch 0 10 [0, 3, 4, 1, 7, 2, 6, 5] = out1364 :=
  of_decide_eq_true checkedBatch1360.2.2.2.2

def out1365 : List Schedule := []

def out1366 : List Schedule := []

def out1367 : List Schedule := []

def out1369 : List Schedule := []

private theorem checkedBatch1365 :
    (decide (fastSearch 0 10 [4, 3, 0, 1, 7, 2, 6, 5] = out1365) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 3, 7, 2, 1, 6, 5] = out1366) = true) ∧
    (decide (fastSearch 0 10 [4, 3, 0, 7, 2, 1, 6, 5] = out1367) = true) ∧
    (decide (fastNext 0 [0, 3, 4, 1, 2, 7, 5, 6] = [[[0], [3, 4], [1, 2], [7], [5], [6]],
      [[0], [3, 4], [1], [2, 7], [5], [6]],
      [[0], [3], [4], [1, 2, 7], [5], [6]],
      [[0, 3], [4], [1, 2, 7], [5], [6]],
      [[0, 3, 4], [1, 2, 7], [5], [6]],
      [[0], [3, 4], [1], [2], [7], [5, 6]],
      [[0], [3], [4], [1, 2], [7], [5, 6]],
      [[0, 3, 4], [1, 2], [7], [5, 6]],
      [[0], [3], [4], [1], [2, 7], [5, 6]],
      [[0, 3, 4], [1], [2, 7], [5, 6]],
      [[0], [3, 4], [1, 2, 7], [5, 6]],
      [[0, 3, 4], [1, 2, 7], [5, 6]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 1, 4, 7, 5, 2, 6] = out1369) = true) := by decide +kernel

theorem checked1365 : fastSearch 0 10 [4, 3, 0, 1, 7, 2, 6, 5] = out1365 :=
  of_decide_eq_true checkedBatch1365.1

theorem checked1366 : fastSearch 0 10 [0, 4, 3, 7, 2, 1, 6, 5] = out1366 :=
  of_decide_eq_true checkedBatch1365.2.1

theorem checked1367 : fastSearch 0 10 [4, 3, 0, 7, 2, 1, 6, 5] = out1367 :=
  of_decide_eq_true checkedBatch1365.2.2.1

theorem next1368 : fastNext 0 [0, 3, 4, 1, 2, 7, 5, 6] = [[[0], [3, 4], [1, 2], [7], [5], [6]], [[0], [3, 4], [1], [2, 7], [5], [6]], [[0], [3], [4], [1, 2, 7], [5], [6]], [[0, 3], [4], [1, 2, 7], [5], [6]], [[0, 3, 4], [1, 2, 7], [5], [6]], [[0], [3, 4], [1], [2], [7], [5, 6]], [[0], [3], [4], [1, 2], [7], [5, 6]], [[0, 3, 4], [1, 2], [7], [5, 6]], [[0], [3], [4], [1], [2, 7], [5, 6]], [[0, 3, 4], [1], [2, 7], [5, 6]], [[0], [3, 4], [1, 2, 7], [5, 6]], [[0, 3, 4], [1, 2, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch1365.2.2.2.1

theorem checked1369 : fastSearch 0 11 [0, 3, 1, 4, 7, 5, 2, 6] = out1369 :=
  of_decide_eq_true checkedBatch1365.2.2.2.2

def out1370 : List Schedule := []

def out1372 : List Schedule := []

def out1373 : List Schedule := []

def out1374 : List Schedule := []

private theorem checkedBatch1370 :
    (decide (fastSearch 0 11 [3, 0, 1, 4, 7, 5, 2, 6] = out1370) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 4, 2, 5, 7, 6] = [[[0], [3], [1, 4], [2, 5], [7], [6]],
      [[0], [3], [1, 4], [2], [5, 7], [6]],
      [[0], [3], [1], [4], [2, 5, 7], [6]],
      [[0, 3], [1], [4], [2, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 5, 3, 1, 4, 2, 7, 6] = out1372) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 1, 5, 7, 4, 6, 2] = out1373) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 5, 1, 7, 4, 6, 2] = out1374) = true) := by decide +kernel

theorem checked1370 : fastSearch 0 11 [3, 0, 1, 4, 7, 5, 2, 6] = out1370 :=
  of_decide_eq_true checkedBatch1370.1

theorem next1371 : fastNext 0 [0, 3, 1, 4, 2, 5, 7, 6] = [[[0], [3], [1, 4], [2, 5], [7], [6]], [[0], [3], [1, 4], [2], [5, 7], [6]], [[0], [3], [1], [4], [2, 5, 7], [6]], [[0, 3], [1], [4], [2, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch1370.2.1

theorem checked1372 : fastSearch 0 11 [0, 5, 3, 1, 4, 2, 7, 6] = out1372 :=
  of_decide_eq_true checkedBatch1370.2.2.1

theorem checked1373 : fastSearch 0 10 [0, 3, 1, 5, 7, 4, 6, 2] = out1373 :=
  of_decide_eq_true checkedBatch1370.2.2.2.1

theorem checked1374 : fastSearch 0 10 [3, 0, 5, 1, 7, 4, 6, 2] = out1374 :=
  of_decide_eq_true checkedBatch1370.2.2.2.2

def out1376 : List Schedule := []

def out1377 : List Schedule := []

def out1378 : List Schedule := []

def out1379 : List Schedule := []

private theorem checkedBatch1375 :
    (decide (fastNext 0 [0, 3, 1, 5, 4, 7, 2, 6] = [[[0], [3], [1, 5], [4, 7], [2], [6]],
      [[0], [3], [1, 5], [4], [7], [2, 6]],
      [[0], [3], [1], [5], [4, 7], [2, 6]],
      [[0, 3], [1, 5], [4, 7], [2, 6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 1, 4, 3, 7, 2, 6] = out1376) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 1, 3, 7, 4, 2, 6] = out1377) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 5, 7, 4, 3, 2, 6] = out1378) = true) ∧
    (decide (fastSearch 0 10 [1, 0, 5, 7, 4, 3, 2, 6] = out1379) = true) := by decide +kernel

theorem next1375 : fastNext 0 [0, 3, 1, 5, 4, 7, 2, 6] = [[[0], [3], [1, 5], [4, 7], [2], [6]], [[0], [3], [1, 5], [4], [7], [2, 6]], [[0], [3], [1], [5], [4, 7], [2, 6]], [[0, 3], [1, 5], [4, 7], [2, 6]]] :=
  of_decide_eq_true checkedBatch1375.1

theorem checked1376 : fastSearch 0 10 [0, 5, 1, 4, 3, 7, 2, 6] = out1376 :=
  of_decide_eq_true checkedBatch1375.2.1

theorem checked1377 : fastSearch 0 10 [0, 5, 1, 3, 7, 4, 2, 6] = out1377 :=
  of_decide_eq_true checkedBatch1375.2.2.1

theorem checked1378 : fastSearch 0 10 [0, 1, 5, 7, 4, 3, 2, 6] = out1378 :=
  of_decide_eq_true checkedBatch1375.2.2.2.1

theorem checked1379 : fastSearch 0 10 [1, 0, 5, 7, 4, 3, 2, 6] = out1379 :=
  of_decide_eq_true checkedBatch1375.2.2.2.2

end MarkedDeterminantCoverage0
