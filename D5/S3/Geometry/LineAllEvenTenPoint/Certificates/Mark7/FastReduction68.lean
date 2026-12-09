/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction68
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction68.next1360
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1361 : List Schedule := []

def out1362 : List Schedule := []

def out1364 : List Schedule := []

private theorem checkedBatch1360 :
    (decide (fastNext 7 [2, 3, 0, 1, 6, 4, 5, 7] = [[[2, 3], [0, 1], [6], [4], [5], [7]],
      [[2, 3], [0], [1, 6], [4], [5], [7]],
      [[2], [3], [0, 1, 6], [4], [5], [7]],
      [[2, 3], [0], [1], [6], [4, 5], [7]],
      [[2], [3], [0, 1], [6], [4, 5], [7]],
      [[2], [3], [0], [1, 6], [4, 5], [7]],
      [[2, 3], [0, 1, 6], [4, 5], [7]],
      [[2], [3], [0, 1, 6], [4], [5, 7]],
      [[2, 3], [0, 1], [6], [4, 5, 7]],
      [[2, 3], [0], [1, 6], [4, 5, 7]],
      [[2], [3], [0, 1, 6], [4, 5, 7]],
      [[2, 3], [0, 1, 6], [4, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 3, 6, 4, 1, 5, 7] = out1361) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 3, 6, 4, 1, 7, 5] = out1362) = true) ∧
    (decide (fastNext 7 [2, 0, 3, 1, 4, 6, 5, 7] = [[[2], [0, 3], [1, 4], [6], [5], [7]],
      [[2], [0, 3], [1], [4, 6], [5], [7]],
      [[2], [0], [3], [1, 4, 6], [5], [7]],
      [[2], [0], [3], [1, 4, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [4, 2, 0, 3, 1, 6, 5, 7] = out1364) = true) := by decide +kernel

theorem next1360 : fastNext 7 [2, 3, 0, 1, 6, 4, 5, 7] = [[[2, 3], [0, 1], [6], [4], [5], [7]], [[2, 3], [0], [1, 6], [4], [5], [7]], [[2], [3], [0, 1, 6], [4], [5], [7]], [[2, 3], [0], [1], [6], [4, 5], [7]], [[2], [3], [0, 1], [6], [4, 5], [7]], [[2], [3], [0], [1, 6], [4, 5], [7]], [[2, 3], [0, 1, 6], [4, 5], [7]], [[2], [3], [0, 1, 6], [4], [5, 7]], [[2, 3], [0, 1], [6], [4, 5, 7]], [[2, 3], [0], [1, 6], [4, 5, 7]], [[2], [3], [0, 1, 6], [4, 5, 7]], [[2, 3], [0, 1, 6], [4, 5, 7]]] :=
  of_decide_eq_true checkedBatch1360.1

theorem checked1361 : fastSearch 7 11 [2, 0, 3, 6, 4, 1, 5, 7] = out1361 :=
  of_decide_eq_true checkedBatch1360.2.1

theorem checked1362 : fastSearch 7 11 [2, 0, 3, 6, 4, 1, 7, 5] = out1362 :=
  of_decide_eq_true checkedBatch1360.2.2.1

theorem next1363 : fastNext 7 [2, 0, 3, 1, 4, 6, 5, 7] = [[[2], [0, 3], [1, 4], [6], [5], [7]], [[2], [0, 3], [1], [4, 6], [5], [7]], [[2], [0], [3], [1, 4, 6], [5], [7]], [[2], [0], [3], [1, 4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch1360.2.2.2.1

theorem checked1364 : fastSearch 7 11 [4, 2, 0, 3, 1, 6, 5, 7] = out1364 :=
  of_decide_eq_true checkedBatch1360.2.2.2.2

def out1365 : List Schedule := []

def out1366 : List Schedule := []

def out1368 : List Schedule := []

def out1369 : List Schedule := []

private theorem checkedBatch1365 :
    (decide (fastSearch 7 10 [2, 0, 4, 6, 3, 5, 1, 7] = out1365) = true) ∧
    (decide (fastSearch 7 10 [2, 4, 0, 6, 3, 7, 5, 1] = out1366) = true) ∧
    (decide (fastNext 7 [2, 0, 4, 3, 6, 1, 5, 7] = [[[2], [0, 4], [3, 6], [1], [5], [7]],
      [[2], [0, 4], [3], [6], [1, 5], [7]],
      [[2], [0], [4], [3, 6], [1, 5], [7]],
      [[2], [0, 4], [3, 6], [1, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 3, 2, 6, 1, 5, 7] = out1368) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 2, 6, 3, 1, 5, 7] = out1369) = true) := by decide +kernel

theorem checked1365 : fastSearch 7 10 [2, 0, 4, 6, 3, 5, 1, 7] = out1365 :=
  of_decide_eq_true checkedBatch1365.1

theorem checked1366 : fastSearch 7 10 [2, 4, 0, 6, 3, 7, 5, 1] = out1366 :=
  of_decide_eq_true checkedBatch1365.2.1

theorem next1367 : fastNext 7 [2, 0, 4, 3, 6, 1, 5, 7] = [[[2], [0, 4], [3, 6], [1], [5], [7]], [[2], [0, 4], [3], [6], [1, 5], [7]], [[2], [0], [4], [3, 6], [1, 5], [7]], [[2], [0, 4], [3, 6], [1, 5, 7]]] :=
  of_decide_eq_true checkedBatch1365.2.2.1

theorem checked1368 : fastSearch 7 10 [4, 0, 3, 2, 6, 1, 5, 7] = out1368 :=
  of_decide_eq_true checkedBatch1365.2.2.2.1

theorem checked1369 : fastSearch 7 10 [4, 0, 2, 6, 3, 1, 5, 7] = out1369 :=
  of_decide_eq_true checkedBatch1365.2.2.2.2

def out1370 : List Schedule := []

def out1371 : List Schedule := []

def out1372 : List Schedule := []

def out1373 : List Schedule := []

def out1374 : List Schedule := []

private theorem checkedBatch1370 :
    (decide (fastSearch 7 10 [0, 4, 6, 3, 2, 1, 5, 7] = out1370) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 2, 3, 6, 5, 1, 7] = out1371) = true) ∧
    (decide (fastSearch 7 10 [0, 4, 2, 6, 3, 5, 1, 7] = out1372) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 6, 3, 2, 5, 1, 7] = out1373) = true) ∧
    (decide (fastSearch 7 10 [0, 4, 6, 3, 2, 1, 7, 5] = out1374) = true) := by decide +kernel

theorem checked1370 : fastSearch 7 10 [0, 4, 6, 3, 2, 1, 5, 7] = out1370 :=
  of_decide_eq_true checkedBatch1370.1

theorem checked1371 : fastSearch 7 10 [4, 0, 2, 3, 6, 5, 1, 7] = out1371 :=
  of_decide_eq_true checkedBatch1370.2.1

theorem checked1372 : fastSearch 7 10 [0, 4, 2, 6, 3, 5, 1, 7] = out1372 :=
  of_decide_eq_true checkedBatch1370.2.2.1

theorem checked1373 : fastSearch 7 10 [4, 0, 6, 3, 2, 5, 1, 7] = out1373 :=
  of_decide_eq_true checkedBatch1370.2.2.2.1

theorem checked1374 : fastSearch 7 10 [0, 4, 6, 3, 2, 1, 7, 5] = out1374 :=
  of_decide_eq_true checkedBatch1370.2.2.2.2

def out1375 : List Schedule := []

def out1376 : List Schedule := []

def out1377 : List Schedule := []

def out1378 : List Schedule := []

private theorem checkedBatch1375 :
    (decide (fastSearch 7 10 [4, 0, 3, 2, 6, 7, 5, 1] = out1375) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 2, 6, 3, 7, 5, 1] = out1376) = true) ∧
    (decide (fastSearch 7 10 [0, 4, 6, 3, 2, 7, 5, 1] = out1377) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 6, 3, 2, 7, 5, 1] = out1378) = true) ∧
    (decide (fastNext 7 [0, 4, 2, 3, 6, 1, 5, 7] = [[[0, 4], [2, 3], [6], [1], [5], [7]],
      [[0, 4], [2], [3, 6], [1], [5], [7]],
      [[0], [4], [2, 3, 6], [1], [5], [7]],
      [[0, 4], [2], [3], [6], [1, 5], [7]],
      [[0], [4], [2, 3], [6], [1, 5], [7]],
      [[0], [4], [2], [3, 6], [1, 5], [7]],
      [[0, 4], [2, 3, 6], [1, 5], [7]],
      [[0], [4], [2, 3, 6], [1], [5, 7]],
      [[0, 4], [2, 3], [6], [1, 5, 7]],
      [[0, 4], [2], [3, 6], [1, 5, 7]],
      [[0], [4], [2, 3, 6], [1, 5, 7]],
      [[0, 4], [2, 3, 6], [1, 5, 7]]]) = true) := by decide +kernel

theorem checked1375 : fastSearch 7 10 [4, 0, 3, 2, 6, 7, 5, 1] = out1375 :=
  of_decide_eq_true checkedBatch1375.1

theorem checked1376 : fastSearch 7 10 [4, 0, 2, 6, 3, 7, 5, 1] = out1376 :=
  of_decide_eq_true checkedBatch1375.2.1

theorem checked1377 : fastSearch 7 10 [0, 4, 6, 3, 2, 7, 5, 1] = out1377 :=
  of_decide_eq_true checkedBatch1375.2.2.1

theorem checked1378 : fastSearch 7 10 [4, 0, 6, 3, 2, 7, 5, 1] = out1378 :=
  of_decide_eq_true checkedBatch1375.2.2.2.1

theorem next1379 : fastNext 7 [0, 4, 2, 3, 6, 1, 5, 7] = [[[0, 4], [2, 3], [6], [1], [5], [7]], [[0, 4], [2], [3, 6], [1], [5], [7]], [[0], [4], [2, 3, 6], [1], [5], [7]], [[0, 4], [2], [3], [6], [1, 5], [7]], [[0], [4], [2, 3], [6], [1, 5], [7]], [[0], [4], [2], [3, 6], [1, 5], [7]], [[0, 4], [2, 3, 6], [1, 5], [7]], [[0], [4], [2, 3, 6], [1], [5, 7]], [[0, 4], [2, 3], [6], [1, 5, 7]], [[0, 4], [2], [3, 6], [1, 5, 7]], [[0], [4], [2, 3, 6], [1, 5, 7]], [[0, 4], [2, 3, 6], [1, 5, 7]]] :=
  of_decide_eq_true checkedBatch1375.2.2.2.2

end MarkedDeterminantCoverage7
