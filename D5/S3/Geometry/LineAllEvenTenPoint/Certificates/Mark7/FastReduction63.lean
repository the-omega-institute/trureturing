/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction63
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction63.checked1260
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1260 : List Schedule := []

def out1262 : List Schedule := []

def out1263 : List Schedule := []

private theorem checkedBatch1260 :
    (decide (fastSearch 7 11 [1, 3, 2, 6, 4, 0, 7, 5] = out1260) = true) ∧
    (decide (fastNext 7 [1, 3, 2, 0, 4, 6, 5, 7] = [[[1, 3], [2], [0, 4], [6], [5], [7]],
      [[1, 3], [2], [0], [4, 6], [5], [7]],
      [[1], [3], [2], [0, 4, 6], [5], [7]],
      [[1], [3], [2], [0, 4, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [2, 3, 1, 6, 0, 4, 5, 7] = out1262) = true) ∧
    (decide (fastSearch 7 10 [2, 3, 1, 6, 0, 7, 5, 4] = out1263) = true) ∧
    (decide (fastNext 7 [2, 1, 3, 0, 6, 4, 5, 7] = [[[2], [1, 3], [0, 6], [4], [5], [7]],
      [[2], [1, 3], [0], [6], [4, 5], [7]],
      [[2], [1], [3], [0, 6], [4, 5], [7]],
      [[2], [1, 3], [0, 6], [4, 5, 7]]]) = true) := by decide +kernel

theorem checked1260 : fastSearch 7 11 [1, 3, 2, 6, 4, 0, 7, 5] = out1260 :=
  of_decide_eq_true checkedBatch1260.1

theorem next1261 : fastNext 7 [1, 3, 2, 0, 4, 6, 5, 7] = [[[1, 3], [2], [0, 4], [6], [5], [7]], [[1, 3], [2], [0], [4, 6], [5], [7]], [[1], [3], [2], [0, 4, 6], [5], [7]], [[1], [3], [2], [0, 4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch1260.2.1

theorem checked1262 : fastSearch 7 10 [2, 3, 1, 6, 0, 4, 5, 7] = out1262 :=
  of_decide_eq_true checkedBatch1260.2.2.1

theorem checked1263 : fastSearch 7 10 [2, 3, 1, 6, 0, 7, 5, 4] = out1263 :=
  of_decide_eq_true checkedBatch1260.2.2.2.1

theorem next1264 : fastNext 7 [2, 1, 3, 0, 6, 4, 5, 7] = [[[2], [1, 3], [0, 6], [4], [5], [7]], [[2], [1, 3], [0], [6], [4, 5], [7]], [[2], [1], [3], [0, 6], [4, 5], [7]], [[2], [1, 3], [0, 6], [4, 5, 7]]] :=
  of_decide_eq_true checkedBatch1260.2.2.2.2

def out1265 : List Schedule := []

def out1266 : List Schedule := []

def out1267 : List Schedule := []

def out1268 : List Schedule := []

def out1269 : List Schedule := []

private theorem checkedBatch1265 :
    (decide (fastSearch 7 11 [2, 1, 0, 6, 3, 4, 5, 7] = out1265) = true) ∧
    (decide (fastSearch 7 10 [6, 2, 1, 3, 0, 4, 5, 7] = out1266) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 6, 3, 4, 0, 5, 7] = out1267) = true) ∧
    (decide (fastSearch 7 10 [1, 6, 2, 3, 4, 0, 5, 7] = out1268) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 6, 3, 0, 5, 4, 7] = out1269) = true) := by decide +kernel

theorem checked1265 : fastSearch 7 11 [2, 1, 0, 6, 3, 4, 5, 7] = out1265 :=
  of_decide_eq_true checkedBatch1265.1

theorem checked1266 : fastSearch 7 10 [6, 2, 1, 3, 0, 4, 5, 7] = out1266 :=
  of_decide_eq_true checkedBatch1265.2.1

theorem checked1267 : fastSearch 7 10 [2, 1, 6, 3, 4, 0, 5, 7] = out1267 :=
  of_decide_eq_true checkedBatch1265.2.2.1

theorem checked1268 : fastSearch 7 10 [1, 6, 2, 3, 4, 0, 5, 7] = out1268 :=
  of_decide_eq_true checkedBatch1265.2.2.2.1

theorem checked1269 : fastSearch 7 10 [2, 1, 6, 3, 0, 5, 4, 7] = out1269 :=
  of_decide_eq_true checkedBatch1265.2.2.2.2

def out1270 : List Schedule := []

def out1271 : List Schedule := []

def out1272 : List Schedule := []

def out1273 : List Schedule := []

def out1274 : List Schedule := []

private theorem checkedBatch1270 :
    (decide (fastSearch 7 10 [1, 6, 2, 3, 0, 5, 4, 7] = out1270) = true) ∧
    (decide (fastSearch 7 10 [1, 2, 6, 3, 5, 4, 0, 7] = out1271) = true) ∧
    (decide (fastSearch 7 10 [6, 2, 1, 3, 5, 4, 0, 7] = out1272) = true) ∧
    (decide (fastSearch 7 10 [6, 2, 1, 3, 0, 4, 7, 5] = out1273) = true) ∧
    (decide (fastSearch 7 10 [6, 2, 1, 3, 0, 7, 5, 4] = out1274) = true) := by decide +kernel

theorem checked1270 : fastSearch 7 10 [1, 6, 2, 3, 0, 5, 4, 7] = out1270 :=
  of_decide_eq_true checkedBatch1270.1

theorem checked1271 : fastSearch 7 10 [1, 2, 6, 3, 5, 4, 0, 7] = out1271 :=
  of_decide_eq_true checkedBatch1270.2.1

theorem checked1272 : fastSearch 7 10 [6, 2, 1, 3, 5, 4, 0, 7] = out1272 :=
  of_decide_eq_true checkedBatch1270.2.2.1

theorem checked1273 : fastSearch 7 10 [6, 2, 1, 3, 0, 4, 7, 5] = out1273 :=
  of_decide_eq_true checkedBatch1270.2.2.2.1

theorem checked1274 : fastSearch 7 10 [6, 2, 1, 3, 0, 7, 5, 4] = out1274 :=
  of_decide_eq_true checkedBatch1270.2.2.2.2

def out1275 : List Schedule := []

def out1276 : List Schedule := []

def out1277 : List Schedule := []

def out1279 : List Schedule := []

private theorem checkedBatch1275 :
    (decide (fastSearch 7 10 [2, 1, 6, 3, 7, 5, 4, 0] = out1275) = true) ∧
    (decide (fastSearch 7 10 [1, 6, 2, 3, 7, 5, 4, 0] = out1276) = true) ∧
    (decide (fastSearch 7 10 [6, 2, 1, 3, 7, 5, 4, 0] = out1277) = true) ∧
    (decide (fastNext 7 [1, 2, 6, 3, 0, 4, 5, 7] = [[[1, 2, 6], [3], [0], [4], [5], [7]],
      [[1, 2], [6], [3], [0, 4], [5], [7]],
      [[1], [2, 6], [3], [0, 4], [5], [7]],
      [[1, 2], [6], [3], [0], [4, 5], [7]],
      [[1], [2, 6], [3], [0], [4, 5], [7]],
      [[1], [2], [6], [3], [0, 4, 5], [7]],
      [[1, 2, 6], [3], [0, 4, 5], [7]],
      [[1, 2, 6], [3], [0], [4], [5, 7]],
      [[1, 2, 6], [3], [0], [4, 5, 7]],
      [[1, 2], [6], [3], [0, 4, 5, 7]],
      [[1], [2, 6], [3], [0, 4, 5, 7]],
      [[1, 2, 6], [3], [0, 4, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 6, 0, 3, 5, 4, 7] = out1279) = true) := by decide +kernel

theorem checked1275 : fastSearch 7 10 [2, 1, 6, 3, 7, 5, 4, 0] = out1275 :=
  of_decide_eq_true checkedBatch1275.1

theorem checked1276 : fastSearch 7 10 [1, 6, 2, 3, 7, 5, 4, 0] = out1276 :=
  of_decide_eq_true checkedBatch1275.2.1

theorem checked1277 : fastSearch 7 10 [6, 2, 1, 3, 7, 5, 4, 0] = out1277 :=
  of_decide_eq_true checkedBatch1275.2.2.1

theorem next1278 : fastNext 7 [1, 2, 6, 3, 0, 4, 5, 7] = [[[1, 2, 6], [3], [0], [4], [5], [7]], [[1, 2], [6], [3], [0, 4], [5], [7]], [[1], [2, 6], [3], [0, 4], [5], [7]], [[1, 2], [6], [3], [0], [4, 5], [7]], [[1], [2, 6], [3], [0], [4, 5], [7]], [[1], [2], [6], [3], [0, 4, 5], [7]], [[1, 2, 6], [3], [0, 4, 5], [7]], [[1, 2, 6], [3], [0], [4], [5, 7]], [[1, 2, 6], [3], [0], [4, 5, 7]], [[1, 2], [6], [3], [0, 4, 5, 7]], [[1], [2, 6], [3], [0, 4, 5, 7]], [[1, 2, 6], [3], [0, 4, 5, 7]]] :=
  of_decide_eq_true checkedBatch1275.2.2.2.1

theorem checked1279 : fastSearch 7 10 [2, 1, 6, 0, 3, 5, 4, 7] = out1279 :=
  of_decide_eq_true checkedBatch1275.2.2.2.2

end MarkedDeterminantCoverage7
