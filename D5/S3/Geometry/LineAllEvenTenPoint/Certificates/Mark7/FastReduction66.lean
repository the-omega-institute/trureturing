/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction66
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction66.checked1320
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1320 : List Schedule := []

def out1321 : List Schedule := []

def out1322 : List Schedule := []

def out1323 : List Schedule := []

def out1324 : List Schedule := []

private theorem checkedBatch1320 :
    (decide (fastSearch 7 11 [1, 6, 2, 0, 4, 3, 5, 7] = out1320) = true) ∧
    (decide (fastSearch 7 11 [1, 2, 0, 6, 4, 5, 3, 7] = out1321) = true) ∧
    (decide (fastSearch 7 11 [1, 0, 6, 2, 4, 5, 3, 7] = out1322) = true) ∧
    (decide (fastSearch 7 11 [1, 6, 2, 0, 4, 3, 7, 5] = out1323) = true) ∧
    (decide (fastSearch 7 11 [1, 6, 2, 0, 4, 7, 5, 3] = out1324) = true) := by decide +kernel

theorem checked1320 : fastSearch 7 11 [1, 6, 2, 0, 4, 3, 5, 7] = out1320 :=
  of_decide_eq_true checkedBatch1320.1

theorem checked1321 : fastSearch 7 11 [1, 2, 0, 6, 4, 5, 3, 7] = out1321 :=
  of_decide_eq_true checkedBatch1320.2.1

theorem checked1322 : fastSearch 7 11 [1, 0, 6, 2, 4, 5, 3, 7] = out1322 :=
  of_decide_eq_true checkedBatch1320.2.2.1

theorem checked1323 : fastSearch 7 11 [1, 6, 2, 0, 4, 3, 7, 5] = out1323 :=
  of_decide_eq_true checkedBatch1320.2.2.2.1

theorem checked1324 : fastSearch 7 11 [1, 6, 2, 0, 4, 7, 5, 3] = out1324 :=
  of_decide_eq_true checkedBatch1320.2.2.2.2

def out1326 : List Schedule := []

def out1327 : List Schedule := []

def out1328 : List Schedule := []

def out1329 : List Schedule := []

private theorem checkedBatch1325 :
    (decide (fastNext 7 [1, 0, 2, 6, 4, 3, 5, 7] = [[[1], [0, 2, 6], [4], [3], [5], [7]],
      [[1], [0, 2], [6], [4], [3, 5], [7]],
      [[1], [0], [2, 6], [4], [3, 5], [7]],
      [[1], [0, 2, 6], [4], [3], [5, 7]],
      [[1], [0, 2, 6], [4], [3, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 12 [1, 6, 4, 3, 2, 0, 5, 7] = out1326) = true) ∧
    (decide (fastSearch 7 12 [1, 3, 2, 0, 4, 6, 7, 5] = out1327) = true) ∧
    (decide (fastSearch 7 12 [1, 0, 4, 3, 2, 6, 7, 5] = out1328) = true) ∧
    (decide (fastSearch 7 12 [1, 4, 3, 2, 0, 6, 7, 5] = out1329) = true) := by decide +kernel

theorem next1325 : fastNext 7 [1, 0, 2, 6, 4, 3, 5, 7] = [[[1], [0, 2, 6], [4], [3], [5], [7]], [[1], [0, 2], [6], [4], [3, 5], [7]], [[1], [0], [2, 6], [4], [3, 5], [7]], [[1], [0, 2, 6], [4], [3], [5, 7]], [[1], [0, 2, 6], [4], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch1325.1

theorem checked1326 : fastSearch 7 12 [1, 6, 4, 3, 2, 0, 5, 7] = out1326 :=
  of_decide_eq_true checkedBatch1325.2.1

theorem checked1327 : fastSearch 7 12 [1, 3, 2, 0, 4, 6, 7, 5] = out1327 :=
  of_decide_eq_true checkedBatch1325.2.2.1

theorem checked1328 : fastSearch 7 12 [1, 0, 4, 3, 2, 6, 7, 5] = out1328 :=
  of_decide_eq_true checkedBatch1325.2.2.2.1

theorem checked1329 : fastSearch 7 12 [1, 4, 3, 2, 0, 6, 7, 5] = out1329 :=
  of_decide_eq_true checkedBatch1325.2.2.2.2

def out1330 : List Schedule := []

def out1331 : List Schedule := []

def out1332 : List Schedule := []

def out1334 : List Schedule := []

private theorem checkedBatch1330 :
    (decide (fastSearch 7 12 [1, 0, 2, 6, 4, 3, 7, 5] = out1330) = true) ∧
    (decide (fastSearch 7 12 [1, 0, 6, 4, 3, 2, 7, 5] = out1331) = true) ∧
    (decide (fastSearch 7 12 [1, 6, 4, 3, 2, 0, 7, 5] = out1332) = true) ∧
    (decide (fastNext 7 [1, 0, 2, 3, 4, 6, 5, 7] = [[[1], [0, 2, 3], [4], [6], [5], [7]],
      [[1], [0, 2], [3, 4], [6], [5], [7]],
      [[1], [0], [2, 3, 4], [6], [5], [7]],
      [[1], [0, 2], [3], [4, 6], [5], [7]],
      [[1], [0], [2, 3], [4, 6], [5], [7]],
      [[1], [0], [2], [3, 4, 6], [5], [7]],
      [[1], [0, 2, 3, 4, 6], [5], [7]],
      [[1], [0, 2, 3], [4], [6], [5, 7]],
      [[1], [0], [2, 3, 4], [6], [5, 7]],
      [[1], [0, 2, 3, 4], [6], [5, 7]],
      [[1], [0], [2], [3, 4, 6], [5, 7]],
      [[1], [0], [2, 3, 4, 6], [5, 7]],
      [[1], [0, 2, 3, 4, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [3, 2, 4, 0, 1, 6, 5, 7] = out1334) = true) := by decide +kernel

theorem checked1330 : fastSearch 7 12 [1, 0, 2, 6, 4, 3, 7, 5] = out1330 :=
  of_decide_eq_true checkedBatch1330.1

theorem checked1331 : fastSearch 7 12 [1, 0, 6, 4, 3, 2, 7, 5] = out1331 :=
  of_decide_eq_true checkedBatch1330.2.1

theorem checked1332 : fastSearch 7 12 [1, 6, 4, 3, 2, 0, 7, 5] = out1332 :=
  of_decide_eq_true checkedBatch1330.2.2.1

theorem next1333 : fastNext 7 [1, 0, 2, 3, 4, 6, 5, 7] = [[[1], [0, 2, 3], [4], [6], [5], [7]], [[1], [0, 2], [3, 4], [6], [5], [7]], [[1], [0], [2, 3, 4], [6], [5], [7]], [[1], [0, 2], [3], [4, 6], [5], [7]], [[1], [0], [2, 3], [4, 6], [5], [7]], [[1], [0], [2], [3, 4, 6], [5], [7]], [[1], [0, 2, 3, 4, 6], [5], [7]], [[1], [0, 2, 3], [4], [6], [5, 7]], [[1], [0], [2, 3, 4], [6], [5, 7]], [[1], [0, 2, 3, 4], [6], [5, 7]], [[1], [0], [2], [3, 4, 6], [5, 7]], [[1], [0], [2, 3, 4, 6], [5, 7]], [[1], [0, 2, 3, 4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch1330.2.2.2.1

theorem checked1334 : fastSearch 7 10 [3, 2, 4, 0, 1, 6, 5, 7] = out1334 :=
  of_decide_eq_true checkedBatch1330.2.2.2.2

def out1335 : List Schedule := []

def out1336 : List Schedule := []

def out1337 : List Schedule := []

def out1338 : List Schedule := []

def out1339 : List Schedule := []

private theorem checkedBatch1335 :
    (decide (fastSearch 7 10 [3, 2, 0, 4, 6, 1, 5, 7] = out1335) = true) ∧
    (decide (fastSearch 7 9 [4, 3, 2, 0, 6, 1, 5, 7] = out1336) = true) ∧
    (decide (fastSearch 7 9 [3, 2, 4, 6, 0, 1, 5, 7] = out1337) = true) ∧
    (decide (fastSearch 7 9 [2, 4, 3, 6, 0, 1, 5, 7] = out1338) = true) ∧
    (decide (fastSearch 7 9 [3, 2, 4, 0, 6, 5, 1, 7] = out1339) = true) := by decide +kernel

theorem checked1335 : fastSearch 7 10 [3, 2, 0, 4, 6, 1, 5, 7] = out1335 :=
  of_decide_eq_true checkedBatch1335.1

theorem checked1336 : fastSearch 7 9 [4, 3, 2, 0, 6, 1, 5, 7] = out1336 :=
  of_decide_eq_true checkedBatch1335.2.1

theorem checked1337 : fastSearch 7 9 [3, 2, 4, 6, 0, 1, 5, 7] = out1337 :=
  of_decide_eq_true checkedBatch1335.2.2.1

theorem checked1338 : fastSearch 7 9 [2, 4, 3, 6, 0, 1, 5, 7] = out1338 :=
  of_decide_eq_true checkedBatch1335.2.2.2.1

theorem checked1339 : fastSearch 7 9 [3, 2, 4, 0, 6, 5, 1, 7] = out1339 :=
  of_decide_eq_true checkedBatch1335.2.2.2.2

end MarkedDeterminantCoverage7
