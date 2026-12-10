/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction63
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction63.checked1260
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1260 : List Schedule := []

def out1261 : List Schedule := []

def out1262 : List Schedule := []

def out1263 : List Schedule := []

def out1264 : List Schedule := []

private theorem checkedBatch1260 :
    (decide (fastSearch 0 12 [2, 0, 4, 3, 1, 5, 7, 6] = out1260) = true) ∧
    (decide (fastSearch 0 12 [2, 0, 1, 5, 4, 3, 7, 6] = out1261) = true) ∧
    (decide (fastSearch 0 12 [2, 0, 5, 4, 3, 1, 7, 6] = out1262) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 4, 2, 7, 1, 5, 6] = out1263) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 4, 7, 1, 6, 5] = out1264) = true) := by decide +kernel

theorem checked1260 : fastSearch 0 12 [2, 0, 4, 3, 1, 5, 7, 6] = out1260 :=
  of_decide_eq_true checkedBatch1260.1

theorem checked1261 : fastSearch 0 12 [2, 0, 1, 5, 4, 3, 7, 6] = out1261 :=
  of_decide_eq_true checkedBatch1260.2.1

theorem checked1262 : fastSearch 0 12 [2, 0, 5, 4, 3, 1, 7, 6] = out1262 :=
  of_decide_eq_true checkedBatch1260.2.2.1

theorem checked1263 : fastSearch 0 10 [0, 3, 4, 2, 7, 1, 5, 6] = out1263 :=
  of_decide_eq_true checkedBatch1260.2.2.2.1

theorem checked1264 : fastSearch 0 10 [0, 3, 2, 4, 7, 1, 6, 5] = out1264 :=
  of_decide_eq_true checkedBatch1260.2.2.2.2

def out1265 : List Schedule := []

def out1267 : List Schedule := []

def out1268 : List Schedule := []

def out1269 : List Schedule := []

private theorem checkedBatch1265 :
    (decide (fastSearch 0 10 [3, 0, 4, 2, 7, 1, 6, 5] = out1265) = true) ∧
    (decide (fastNext 0 [0, 3, 2, 4, 1, 7, 5, 6] = [[[0], [3], [2, 4], [1, 7], [5], [6]],
      [[0], [3], [2, 4], [1], [7], [5, 6]],
      [[0], [3], [2], [4], [1, 7], [5, 6]],
      [[0, 3], [2, 4], [1, 7], [5, 6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 7, 1, 5, 4, 6] = out1267) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 7, 1, 4, 6, 5] = out1268) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 1, 7, 6, 5, 4] = out1269) = true) := by decide +kernel

theorem checked1265 : fastSearch 0 10 [3, 0, 4, 2, 7, 1, 6, 5] = out1265 :=
  of_decide_eq_true checkedBatch1265.1

theorem next1266 : fastNext 0 [0, 3, 2, 4, 1, 7, 5, 6] = [[[0], [3], [2, 4], [1, 7], [5], [6]], [[0], [3], [2, 4], [1], [7], [5, 6]], [[0], [3], [2], [4], [1, 7], [5, 6]], [[0, 3], [2, 4], [1, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch1265.2.1

theorem checked1267 : fastSearch 0 10 [0, 3, 2, 7, 1, 5, 4, 6] = out1267 :=
  of_decide_eq_true checkedBatch1265.2.2.1

theorem checked1268 : fastSearch 0 10 [0, 3, 2, 7, 1, 4, 6, 5] = out1268 :=
  of_decide_eq_true checkedBatch1265.2.2.2.1

theorem checked1269 : fastSearch 0 10 [0, 3, 2, 1, 7, 6, 5, 4] = out1269 :=
  of_decide_eq_true checkedBatch1265.2.2.2.2

def out1271 : List Schedule := []

def out1272 : List Schedule := []

def out1273 : List Schedule := []

def out1274 : List Schedule := []

private theorem checkedBatch1270 :
    (decide (fastNext 0 [0, 3, 2, 1, 7, 4, 5, 6] = [[[0], [3], [2], [1, 7], [4, 5], [6]],
      [[0], [3], [2], [1, 7], [4], [5, 6]],
      [[0], [3], [2], [1], [7], [4, 5, 6]],
      [[0, 3], [2], [1], [7], [4, 5, 6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 7, 3, 2, 4, 1, 5, 6] = out1271) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 7, 4, 5, 1, 6] = out1272) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 7, 3, 4, 5, 1, 6] = out1273) = true) ∧
    (decide (fastSearch 0 10 [7, 3, 2, 0, 4, 5, 1, 6] = out1274) = true) := by decide +kernel

theorem next1270 : fastNext 0 [0, 3, 2, 1, 7, 4, 5, 6] = [[[0], [3], [2], [1, 7], [4, 5], [6]], [[0], [3], [2], [1, 7], [4], [5, 6]], [[0], [3], [2], [1], [7], [4, 5, 6]], [[0, 3], [2], [1], [7], [4, 5, 6]]] :=
  of_decide_eq_true checkedBatch1270.1

theorem checked1271 : fastSearch 0 10 [0, 7, 3, 2, 4, 1, 5, 6] = out1271 :=
  of_decide_eq_true checkedBatch1270.2.1

theorem checked1272 : fastSearch 0 10 [0, 3, 2, 7, 4, 5, 1, 6] = out1272 :=
  of_decide_eq_true checkedBatch1270.2.2.1

theorem checked1273 : fastSearch 0 10 [0, 2, 7, 3, 4, 5, 1, 6] = out1273 :=
  of_decide_eq_true checkedBatch1270.2.2.2.1

theorem checked1274 : fastSearch 0 10 [7, 3, 2, 0, 4, 5, 1, 6] = out1274 :=
  of_decide_eq_true checkedBatch1270.2.2.2.2

def out1275 : List Schedule := []

def out1276 : List Schedule := []

def out1277 : List Schedule := []

def out1278 : List Schedule := []

def out1279 : List Schedule := []

private theorem checkedBatch1275 :
    (decide (fastSearch 0 10 [0, 3, 2, 7, 4, 1, 6, 5] = out1275) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 7, 3, 4, 1, 6, 5] = out1276) = true) ∧
    (decide (fastSearch 0 10 [7, 3, 2, 0, 4, 1, 6, 5] = out1277) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 3, 7, 4, 6, 5, 1] = out1278) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 3, 7, 4, 6, 5, 1] = out1279) = true) := by decide +kernel

theorem checked1275 : fastSearch 0 10 [0, 3, 2, 7, 4, 1, 6, 5] = out1275 :=
  of_decide_eq_true checkedBatch1275.1

theorem checked1276 : fastSearch 0 10 [0, 2, 7, 3, 4, 1, 6, 5] = out1276 :=
  of_decide_eq_true checkedBatch1275.2.1

theorem checked1277 : fastSearch 0 10 [7, 3, 2, 0, 4, 1, 6, 5] = out1277 :=
  of_decide_eq_true checkedBatch1275.2.2.1

theorem checked1278 : fastSearch 0 10 [0, 2, 3, 7, 4, 6, 5, 1] = out1278 :=
  of_decide_eq_true checkedBatch1275.2.2.2.1

theorem checked1279 : fastSearch 0 10 [2, 0, 3, 7, 4, 6, 5, 1] = out1279 :=
  of_decide_eq_true checkedBatch1275.2.2.2.2

end MarkedDeterminantCoverage0
