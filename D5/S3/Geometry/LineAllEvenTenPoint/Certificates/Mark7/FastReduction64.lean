/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction64
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction64.checked1280
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1280 : List Schedule := []

def out1281 : List Schedule := []

def out1283 : List Schedule := []

def out1284 : List Schedule := []

private theorem checkedBatch1280 :
    (decide (fastSearch 7 10 [1, 2, 6, 0, 5, 3, 4, 7] = out1280) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 6, 0, 5, 3, 7, 4] = out1281) = true) ∧
    (decide (fastNext 7 [1, 2, 0, 6, 3, 5, 4, 7] = [[[1, 2], [0, 6], [3], [5], [4], [7]],
      [[1, 2], [0], [6], [3, 5], [4], [7]],
      [[1], [2], [0, 6], [3, 5], [4], [7]],
      [[1, 2], [0, 6], [3, 5], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 1, 6, 3, 0, 5, 4, 7] = out1283) = true) ∧
    (decide (fastSearch 7 11 [1, 2, 6, 3, 0, 4, 7, 5] = out1284) = true) := by decide +kernel

theorem checked1280 : fastSearch 7 10 [1, 2, 6, 0, 5, 3, 4, 7] = out1280 :=
  of_decide_eq_true checkedBatch1280.1

theorem checked1281 : fastSearch 7 10 [2, 1, 6, 0, 5, 3, 7, 4] = out1281 :=
  of_decide_eq_true checkedBatch1280.2.1

theorem next1282 : fastNext 7 [1, 2, 0, 6, 3, 5, 4, 7] = [[[1, 2], [0, 6], [3], [5], [4], [7]], [[1, 2], [0], [6], [3, 5], [4], [7]], [[1], [2], [0, 6], [3, 5], [4], [7]], [[1, 2], [0, 6], [3, 5], [4, 7]]] :=
  of_decide_eq_true checkedBatch1280.2.2.1

theorem checked1283 : fastSearch 7 11 [2, 1, 6, 3, 0, 5, 4, 7] = out1283 :=
  of_decide_eq_true checkedBatch1280.2.2.2.1

theorem checked1284 : fastSearch 7 11 [1, 2, 6, 3, 0, 4, 7, 5] = out1284 :=
  of_decide_eq_true checkedBatch1280.2.2.2.2

def out1285 : List Schedule := []

def out1286 : List Schedule := []

def out1287 : List Schedule := []

def out1288 : List Schedule := []

private theorem checkedBatch1285 :
    (decide (fastSearch 7 11 [2, 1, 3, 0, 6, 7, 5, 4] = out1285) = true) ∧
    (decide (fastSearch 7 11 [2, 1, 0, 6, 3, 7, 5, 4] = out1286) = true) ∧
    (decide (fastSearch 7 11 [1, 2, 6, 3, 0, 7, 5, 4] = out1287) = true) ∧
    (decide (fastSearch 7 11 [2, 1, 6, 3, 0, 7, 5, 4] = out1288) = true) ∧
    (decide (fastNext 7 [1, 2, 0, 3, 6, 4, 5, 7] = [[[1, 2], [0, 3], [6], [4], [5], [7]],
      [[1, 2], [0], [3, 6], [4], [5], [7]],
      [[1], [2], [0, 3, 6], [4], [5], [7]],
      [[1, 2], [0], [3], [6], [4, 5], [7]],
      [[1], [2], [0, 3], [6], [4, 5], [7]],
      [[1], [2], [0], [3, 6], [4, 5], [7]],
      [[1, 2], [0, 3, 6], [4, 5], [7]],
      [[1], [2], [0, 3, 6], [4], [5, 7]],
      [[1, 2], [0, 3], [6], [4, 5, 7]],
      [[1, 2], [0], [3, 6], [4, 5, 7]],
      [[1], [2], [0, 3, 6], [4, 5, 7]],
      [[1, 2], [0, 3, 6], [4, 5, 7]]]) = true) := by decide +kernel

theorem checked1285 : fastSearch 7 11 [2, 1, 3, 0, 6, 7, 5, 4] = out1285 :=
  of_decide_eq_true checkedBatch1285.1

theorem checked1286 : fastSearch 7 11 [2, 1, 0, 6, 3, 7, 5, 4] = out1286 :=
  of_decide_eq_true checkedBatch1285.2.1

theorem checked1287 : fastSearch 7 11 [1, 2, 6, 3, 0, 7, 5, 4] = out1287 :=
  of_decide_eq_true checkedBatch1285.2.2.1

theorem checked1288 : fastSearch 7 11 [2, 1, 6, 3, 0, 7, 5, 4] = out1288 :=
  of_decide_eq_true checkedBatch1285.2.2.2.1

theorem next1289 : fastNext 7 [1, 2, 0, 3, 6, 4, 5, 7] = [[[1, 2], [0, 3], [6], [4], [5], [7]], [[1, 2], [0], [3, 6], [4], [5], [7]], [[1], [2], [0, 3, 6], [4], [5], [7]], [[1, 2], [0], [3], [6], [4, 5], [7]], [[1], [2], [0, 3], [6], [4, 5], [7]], [[1], [2], [0], [3, 6], [4, 5], [7]], [[1, 2], [0, 3, 6], [4, 5], [7]], [[1], [2], [0, 3, 6], [4], [5, 7]], [[1, 2], [0, 3], [6], [4, 5, 7]], [[1, 2], [0], [3, 6], [4, 5, 7]], [[1], [2], [0, 3, 6], [4, 5, 7]], [[1, 2], [0, 3, 6], [4, 5, 7]]] :=
  of_decide_eq_true checkedBatch1285.2.2.2.2

def out1290 : List Schedule := []

def out1291 : List Schedule := []

def out1292 : List Schedule := []

def out1293 : List Schedule := []

def out1294 : List Schedule := []

private theorem checkedBatch1290 :
    (decide (fastSearch 7 10 [3, 1, 6, 0, 2, 4, 5, 7] = out1290) = true) ∧
    (decide (fastSearch 7 9 [6, 3, 1, 0, 4, 2, 5, 7] = out1291) = true) ∧
    (decide (fastSearch 7 9 [3, 1, 6, 4, 0, 2, 5, 7] = out1292) = true) ∧
    (decide (fastSearch 7 9 [1, 6, 3, 4, 0, 2, 5, 7] = out1293) = true) ∧
    (decide (fastSearch 7 9 [3, 1, 6, 0, 4, 5, 2, 7] = out1294) = true) := by decide +kernel

theorem checked1290 : fastSearch 7 10 [3, 1, 6, 0, 2, 4, 5, 7] = out1290 :=
  of_decide_eq_true checkedBatch1290.1

theorem checked1291 : fastSearch 7 9 [6, 3, 1, 0, 4, 2, 5, 7] = out1291 :=
  of_decide_eq_true checkedBatch1290.2.1

theorem checked1292 : fastSearch 7 9 [3, 1, 6, 4, 0, 2, 5, 7] = out1292 :=
  of_decide_eq_true checkedBatch1290.2.2.1

theorem checked1293 : fastSearch 7 9 [1, 6, 3, 4, 0, 2, 5, 7] = out1293 :=
  of_decide_eq_true checkedBatch1290.2.2.2.1

theorem checked1294 : fastSearch 7 9 [3, 1, 6, 0, 4, 5, 2, 7] = out1294 :=
  of_decide_eq_true checkedBatch1290.2.2.2.2

def out1295 : List Schedule := []

def out1296 : List Schedule := []

def out1297 : List Schedule := []

def out1298 : List Schedule := []

def out1299 : List Schedule := []

private theorem checkedBatch1295 :
    (decide (fastSearch 7 9 [1, 6, 3, 0, 4, 5, 2, 7] = out1295) = true) ∧
    (decide (fastSearch 7 9 [1, 3, 6, 4, 0, 5, 2, 7] = out1296) = true) ∧
    (decide (fastSearch 7 9 [6, 3, 1, 4, 0, 5, 2, 7] = out1297) = true) ∧
    (decide (fastSearch 7 9 [6, 3, 1, 0, 4, 2, 7, 5] = out1298) = true) ∧
    (decide (fastSearch 7 9 [6, 3, 1, 0, 4, 7, 5, 2] = out1299) = true) := by decide +kernel

theorem checked1295 : fastSearch 7 9 [1, 6, 3, 0, 4, 5, 2, 7] = out1295 :=
  of_decide_eq_true checkedBatch1295.1

theorem checked1296 : fastSearch 7 9 [1, 3, 6, 4, 0, 5, 2, 7] = out1296 :=
  of_decide_eq_true checkedBatch1295.2.1

theorem checked1297 : fastSearch 7 9 [6, 3, 1, 4, 0, 5, 2, 7] = out1297 :=
  of_decide_eq_true checkedBatch1295.2.2.1

theorem checked1298 : fastSearch 7 9 [6, 3, 1, 0, 4, 2, 7, 5] = out1298 :=
  of_decide_eq_true checkedBatch1295.2.2.2.1

theorem checked1299 : fastSearch 7 9 [6, 3, 1, 0, 4, 7, 5, 2] = out1299 :=
  of_decide_eq_true checkedBatch1295.2.2.2.2

end MarkedDeterminantCoverage7
