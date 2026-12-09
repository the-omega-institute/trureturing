/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction66
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction66.checked1320
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1320 : List Schedule := []

def out1321 : List Schedule := []

def out1322 : List Schedule := []

def out1323 : List Schedule := []

def out1324 : List Schedule := []

private theorem checkedBatch1320 :
    (decide (fastSearch 0 10 [0, 2, 4, 7, 1, 3, 6, 5] = out1320) = true) ∧
    (decide (fastSearch 0 10 [4, 2, 0, 7, 1, 3, 6, 5] = out1321) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 4, 1, 7, 6, 5, 3] = out1322) = true) ∧
    (decide (fastSearch 0 10 [4, 2, 0, 1, 7, 6, 5, 3] = out1323) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 2, 7, 1, 6, 5, 3] = out1324) = true) := by decide +kernel

theorem checked1320 : fastSearch 0 10 [0, 2, 4, 7, 1, 3, 6, 5] = out1320 :=
  of_decide_eq_true checkedBatch1320.1

theorem checked1321 : fastSearch 0 10 [4, 2, 0, 7, 1, 3, 6, 5] = out1321 :=
  of_decide_eq_true checkedBatch1320.2.1

theorem checked1322 : fastSearch 0 10 [0, 2, 4, 1, 7, 6, 5, 3] = out1322 :=
  of_decide_eq_true checkedBatch1320.2.2.1

theorem checked1323 : fastSearch 0 10 [4, 2, 0, 1, 7, 6, 5, 3] = out1323 :=
  of_decide_eq_true checkedBatch1320.2.2.2.1

theorem checked1324 : fastSearch 0 10 [0, 4, 2, 7, 1, 6, 5, 3] = out1324 :=
  of_decide_eq_true checkedBatch1320.2.2.2.2

def out1325 : List Schedule := []

def out1327 : List Schedule := []

def out1328 : List Schedule := []

def out1329 : List Schedule := []

private theorem checkedBatch1325 :
    (decide (fastSearch 0 10 [4, 2, 0, 7, 1, 6, 5, 3] = out1325) = true) ∧
    (decide (fastNext 0 [0, 2, 4, 1, 7, 3, 5, 6] = [[[0], [2, 4], [1, 7], [3], [5], [6]],
      [[0], [2, 4], [1], [7], [3, 5], [6]],
      [[0], [2], [4], [1, 7], [3, 5], [6]],
      [[0, 2, 4], [1, 7], [3, 5], [6]],
      [[0], [2, 4], [1], [7], [3], [5, 6]],
      [[0], [2], [4], [1, 7], [3], [5, 6]],
      [[0, 2, 4], [1, 7], [3], [5, 6]],
      [[0], [2], [4], [1], [7], [3, 5, 6]],
      [[0, 2], [4], [1], [7], [3, 5, 6]],
      [[0, 2, 4], [1], [7], [3, 5, 6]],
      [[0], [2, 4], [1, 7], [3, 5, 6]],
      [[0, 2, 4], [1, 7], [3, 5, 6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 7, 4, 1, 3, 6, 5] = out1327) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 7, 4, 1, 3, 6, 5] = out1328) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 1, 7, 4, 6, 3, 5] = out1329) = true) := by decide +kernel

theorem checked1325 : fastSearch 0 10 [4, 2, 0, 7, 1, 6, 5, 3] = out1325 :=
  of_decide_eq_true checkedBatch1325.1

theorem next1326 : fastNext 0 [0, 2, 4, 1, 7, 3, 5, 6] = [[[0], [2, 4], [1, 7], [3], [5], [6]], [[0], [2, 4], [1], [7], [3, 5], [6]], [[0], [2], [4], [1, 7], [3, 5], [6]], [[0, 2, 4], [1, 7], [3, 5], [6]], [[0], [2, 4], [1], [7], [3], [5, 6]], [[0], [2], [4], [1, 7], [3], [5, 6]], [[0, 2, 4], [1, 7], [3], [5, 6]], [[0], [2], [4], [1], [7], [3, 5, 6]], [[0, 2], [4], [1], [7], [3, 5, 6]], [[0, 2, 4], [1], [7], [3, 5, 6]], [[0], [2, 4], [1, 7], [3, 5, 6]], [[0, 2, 4], [1, 7], [3, 5, 6]]] :=
  of_decide_eq_true checkedBatch1325.2.1

theorem checked1327 : fastSearch 0 10 [0, 2, 7, 4, 1, 3, 6, 5] = out1327 :=
  of_decide_eq_true checkedBatch1325.2.2.1

theorem checked1328 : fastSearch 0 10 [2, 0, 7, 4, 1, 3, 6, 5] = out1328 :=
  of_decide_eq_true checkedBatch1325.2.2.2.1

theorem checked1329 : fastSearch 0 10 [0, 2, 1, 7, 4, 6, 3, 5] = out1329 :=
  of_decide_eq_true checkedBatch1325.2.2.2.2

def out1331 : List Schedule := []

def out1333 : List Schedule := []

def out1334 : List Schedule := []

private theorem checkedBatch1330 :
    (decide (fastNext 0 [0, 2, 1, 4, 7, 3, 6, 5] = [[[0], [2], [1, 4, 7], [3], [6], [5]],
      [[0, 2], [1, 4, 7], [3], [6], [5]],
      [[0], [2], [1, 4], [7], [3, 6], [5]],
      [[0], [2], [1], [4, 7], [3, 6], [5]]]) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 4, 1, 7, 3, 6, 5] = out1331) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 4, 3, 7, 5, 6] = [[[0], [2], [1, 4], [3, 7], [5], [6]],
      [[0], [2], [1, 4], [3], [7], [5, 6]],
      [[0], [2], [1], [4], [3, 7], [5, 6]],
      [[0, 2], [1, 4], [3, 7], [5, 6]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 7, 3, 1, 5, 4, 6] = out1333) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 7, 3, 1, 5, 4, 6] = out1334) = true) := by decide +kernel

theorem next1330 : fastNext 0 [0, 2, 1, 4, 7, 3, 6, 5] = [[[0], [2], [1, 4, 7], [3], [6], [5]], [[0, 2], [1, 4, 7], [3], [6], [5]], [[0], [2], [1, 4], [7], [3, 6], [5]], [[0], [2], [1], [4, 7], [3, 6], [5]]] :=
  of_decide_eq_true checkedBatch1330.1

theorem checked1331 : fastSearch 0 11 [2, 0, 4, 1, 7, 3, 6, 5] = out1331 :=
  of_decide_eq_true checkedBatch1330.2.1

theorem next1332 : fastNext 0 [0, 2, 1, 4, 3, 7, 5, 6] = [[[0], [2], [1, 4], [3, 7], [5], [6]], [[0], [2], [1, 4], [3], [7], [5, 6]], [[0], [2], [1], [4], [3, 7], [5, 6]], [[0, 2], [1, 4], [3, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch1330.2.2.1

theorem checked1333 : fastSearch 0 11 [0, 2, 7, 3, 1, 5, 4, 6] = out1333 :=
  of_decide_eq_true checkedBatch1330.2.2.2.1

theorem checked1334 : fastSearch 0 11 [2, 0, 7, 3, 1, 5, 4, 6] = out1334 :=
  of_decide_eq_true checkedBatch1330.2.2.2.2

def out1335 : List Schedule := []

def out1336 : List Schedule := []

def out1338 : List Schedule := []

def out1339 : List Schedule := []

private theorem checkedBatch1335 :
    (decide (fastSearch 0 11 [0, 2, 3, 1, 7, 5, 6, 4] = out1335) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 1, 7, 3, 5, 6, 4] = out1336) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 3, 7, 5, 4, 6] = [[[0], [2], [1, 3, 7], [5], [4], [6]],
      [[0, 2], [1, 3, 7], [5], [4], [6]],
      [[0], [2], [1, 3], [7], [5], [4, 6]],
      [[0], [2], [1], [3, 7], [5], [4, 6]]]) = true) ∧
    (decide (fastSearch 0 12 [2, 0, 1, 3, 7, 5, 4, 6] = out1338) = true) ∧
    (decide (fastSearch 0 12 [2, 0, 1, 7, 5, 4, 3, 6] = out1339) = true) := by decide +kernel

theorem checked1335 : fastSearch 0 11 [0, 2, 3, 1, 7, 5, 6, 4] = out1335 :=
  of_decide_eq_true checkedBatch1335.1

theorem checked1336 : fastSearch 0 11 [0, 2, 1, 7, 3, 5, 6, 4] = out1336 :=
  of_decide_eq_true checkedBatch1335.2.1

theorem next1337 : fastNext 0 [0, 2, 1, 3, 7, 5, 4, 6] = [[[0], [2], [1, 3, 7], [5], [4], [6]], [[0, 2], [1, 3, 7], [5], [4], [6]], [[0], [2], [1, 3], [7], [5], [4, 6]], [[0], [2], [1], [3, 7], [5], [4, 6]]] :=
  of_decide_eq_true checkedBatch1335.2.2.1

theorem checked1338 : fastSearch 0 12 [2, 0, 1, 3, 7, 5, 4, 6] = out1338 :=
  of_decide_eq_true checkedBatch1335.2.2.2.1

theorem checked1339 : fastSearch 0 12 [2, 0, 1, 7, 5, 4, 3, 6] = out1339 :=
  of_decide_eq_true checkedBatch1335.2.2.2.2

end MarkedDeterminantCoverage0
