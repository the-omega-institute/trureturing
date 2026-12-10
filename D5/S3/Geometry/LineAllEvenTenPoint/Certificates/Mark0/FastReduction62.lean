/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction62
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction62.next1240
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1241 : List Schedule := []

def out1242 : List Schedule := []

def out1244 : List Schedule := []

private theorem checkedBatch1240 :
    (decide (fastNext 0 [0, 1, 2, 6, 3, 5, 7, 4] = [[[0], [1, 2, 6], [3], [5], [7], [4]],
      [[0], [1, 2], [6], [3, 5], [7], [4]],
      [[0], [1], [2, 6], [3, 5], [7], [4]],
      [[0, 1, 2, 6], [3, 5], [7], [4]],
      [[0], [1, 2], [6], [3], [5, 7], [4]],
      [[0], [1], [2, 6], [3], [5, 7], [4]],
      [[0, 1, 2, 6], [3], [5, 7], [4]],
      [[0], [1], [2], [6], [3, 5, 7], [4]],
      [[0, 1], [2], [6], [3, 5, 7], [4]],
      [[0, 1, 2], [6], [3, 5, 7], [4]],
      [[0], [1, 2, 6], [3, 5, 7], [4]],
      [[0, 1, 2, 6], [3, 5, 7], [4]]]) = true) ∧
    (decide (fastSearch 0 12 [2, 1, 0, 6, 3, 5, 7, 4] = out1241) = true) ∧
    (decide (fastSearch 0 12 [6, 3, 2, 1, 0, 5, 7, 4] = out1242) = true) ∧
    (decide (fastNext 0 [0, 1, 2, 3, 6, 5, 4, 7] = [[[0], [1, 2, 3], [6], [5], [4], [7]],
      [[0], [1, 2], [3, 6], [5], [4], [7]],
      [[0], [1], [2, 3, 6], [5], [4], [7]],
      [[0, 1], [2, 3, 6], [5], [4], [7]],
      [[0, 1, 2, 3, 6], [5], [4], [7]],
      [[0], [1, 2], [3], [6], [5], [4, 7]],
      [[0], [1], [2, 3], [6], [5], [4, 7]],
      [[0, 1, 2, 3], [6], [5], [4, 7]],
      [[0], [1], [2], [3, 6], [5], [4, 7]],
      [[0, 1, 2], [3, 6], [5], [4, 7]],
      [[0, 1, 2, 3, 6], [5], [4, 7]]]) = true) ∧
    (decide (fastSearch 0 13 [1, 0, 2, 3, 6, 5, 4, 7] = out1244) = true) := by decide +kernel

theorem next1240 : fastNext 0 [0, 1, 2, 6, 3, 5, 7, 4] = [[[0], [1, 2, 6], [3], [5], [7], [4]], [[0], [1, 2], [6], [3, 5], [7], [4]], [[0], [1], [2, 6], [3, 5], [7], [4]], [[0, 1, 2, 6], [3, 5], [7], [4]], [[0], [1, 2], [6], [3], [5, 7], [4]], [[0], [1], [2, 6], [3], [5, 7], [4]], [[0, 1, 2, 6], [3], [5, 7], [4]], [[0], [1], [2], [6], [3, 5, 7], [4]], [[0, 1], [2], [6], [3, 5, 7], [4]], [[0, 1, 2], [6], [3, 5, 7], [4]], [[0], [1, 2, 6], [3, 5, 7], [4]], [[0, 1, 2, 6], [3, 5, 7], [4]]] :=
  of_decide_eq_true checkedBatch1240.1

theorem checked1241 : fastSearch 0 12 [2, 1, 0, 6, 3, 5, 7, 4] = out1241 :=
  of_decide_eq_true checkedBatch1240.2.1

theorem checked1242 : fastSearch 0 12 [6, 3, 2, 1, 0, 5, 7, 4] = out1242 :=
  of_decide_eq_true checkedBatch1240.2.2.1

theorem next1243 : fastNext 0 [0, 1, 2, 3, 6, 5, 4, 7] = [[[0], [1, 2, 3], [6], [5], [4], [7]], [[0], [1, 2], [3, 6], [5], [4], [7]], [[0], [1], [2, 3, 6], [5], [4], [7]], [[0, 1], [2, 3, 6], [5], [4], [7]], [[0, 1, 2, 3, 6], [5], [4], [7]], [[0], [1, 2], [3], [6], [5], [4, 7]], [[0], [1], [2, 3], [6], [5], [4, 7]], [[0, 1, 2, 3], [6], [5], [4, 7]], [[0], [1], [2], [3, 6], [5], [4, 7]], [[0, 1, 2], [3, 6], [5], [4, 7]], [[0, 1, 2, 3, 6], [5], [4, 7]]] :=
  of_decide_eq_true checkedBatch1240.2.2.2.1

theorem checked1244 : fastSearch 0 13 [1, 0, 2, 3, 6, 5, 4, 7] = out1244 :=
  of_decide_eq_true checkedBatch1240.2.2.2.2

def out1245 : List Schedule := []

def out1246 : List Schedule := []

def out1247 : List Schedule := []

def out1248 : List Schedule := []

def out1249 : List Schedule := []

private theorem checkedBatch1245 :
    (decide (fastSearch 0 13 [2, 1, 0, 3, 6, 5, 4, 7] = out1245) = true) ∧
    (decide (fastSearch 0 13 [0, 3, 2, 1, 6, 5, 4, 7] = out1246) = true) ∧
    (decide (fastSearch 0 13 [3, 2, 1, 0, 6, 5, 4, 7] = out1247) = true) ∧
    (decide (fastSearch 0 13 [1, 0, 2, 6, 5, 4, 3, 7] = out1248) = true) ∧
    (decide (fastSearch 0 13 [2, 1, 0, 6, 5, 4, 3, 7] = out1249) = true) := by decide +kernel

theorem checked1245 : fastSearch 0 13 [2, 1, 0, 3, 6, 5, 4, 7] = out1245 :=
  of_decide_eq_true checkedBatch1245.1

theorem checked1246 : fastSearch 0 13 [0, 3, 2, 1, 6, 5, 4, 7] = out1246 :=
  of_decide_eq_true checkedBatch1245.2.1

theorem checked1247 : fastSearch 0 13 [3, 2, 1, 0, 6, 5, 4, 7] = out1247 :=
  of_decide_eq_true checkedBatch1245.2.2.1

theorem checked1248 : fastSearch 0 13 [1, 0, 2, 6, 5, 4, 3, 7] = out1248 :=
  of_decide_eq_true checkedBatch1245.2.2.2.1

theorem checked1249 : fastSearch 0 13 [2, 1, 0, 6, 5, 4, 3, 7] = out1249 :=
  of_decide_eq_true checkedBatch1245.2.2.2.2

def out1250 : List Schedule := []

def out1251 : List Schedule := []

def out1252 : List Schedule := []

def out1253 : List Schedule := []

def out1254 : List Schedule := []

private theorem checkedBatch1250 :
    (decide (fastSearch 0 13 [0, 1, 6, 5, 4, 3, 2, 7] = out1250) = true) ∧
    (decide (fastSearch 0 13 [1, 0, 6, 5, 4, 3, 2, 7] = out1251) = true) ∧
    (decide (fastSearch 0 13 [0, 6, 5, 4, 3, 2, 1, 7] = out1252) = true) ∧
    (decide (fastSearch 0 13 [6, 5, 4, 3, 2, 1, 0, 7] = out1253) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 2, 3, 5, 1, 7, 6] = out1254) = true) := by decide +kernel

theorem checked1250 : fastSearch 0 13 [0, 1, 6, 5, 4, 3, 2, 7] = out1250 :=
  of_decide_eq_true checkedBatch1250.1

theorem checked1251 : fastSearch 0 13 [1, 0, 6, 5, 4, 3, 2, 7] = out1251 :=
  of_decide_eq_true checkedBatch1250.2.1

theorem checked1252 : fastSearch 0 13 [0, 6, 5, 4, 3, 2, 1, 7] = out1252 :=
  of_decide_eq_true checkedBatch1250.2.2.1

theorem checked1253 : fastSearch 0 13 [6, 5, 4, 3, 2, 1, 0, 7] = out1253 :=
  of_decide_eq_true checkedBatch1250.2.2.2.1

theorem checked1254 : fastSearch 0 11 [0, 4, 2, 3, 5, 1, 7, 6] = out1254 :=
  of_decide_eq_true checkedBatch1250.2.2.2.2

def out1255 : List Schedule := []

def out1256 : List Schedule := []

def out1257 : List Schedule := []

def out1258 : List Schedule := []

private theorem checkedBatch1255 :
    (decide (fastSearch 0 11 [0, 4, 2, 3, 1, 7, 5, 6] = out1255) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 4, 3, 7, 5, 1, 6] = out1256) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 4, 3, 7, 5, 1, 6] = out1257) = true) ∧
    (decide (fastSearch 0 11 [4, 2, 0, 3, 7, 5, 1, 6] = out1258) = true) ∧
    (decide (fastNext 0 [0, 2, 4, 3, 1, 5, 7, 6] = [[[0], [2, 4], [3], [1, 5], [7], [6]],
      [[0], [2, 4], [3], [1], [5, 7], [6]],
      [[0], [2], [4], [3], [1, 5, 7], [6]],
      [[0, 2], [4], [3], [1, 5, 7], [6]],
      [[0, 2, 4], [3], [1, 5, 7], [6]]]) = true) := by decide +kernel

theorem checked1255 : fastSearch 0 11 [0, 4, 2, 3, 1, 7, 5, 6] = out1255 :=
  of_decide_eq_true checkedBatch1255.1

theorem checked1256 : fastSearch 0 11 [0, 2, 4, 3, 7, 5, 1, 6] = out1256 :=
  of_decide_eq_true checkedBatch1255.2.1

theorem checked1257 : fastSearch 0 11 [2, 0, 4, 3, 7, 5, 1, 6] = out1257 :=
  of_decide_eq_true checkedBatch1255.2.2.1

theorem checked1258 : fastSearch 0 11 [4, 2, 0, 3, 7, 5, 1, 6] = out1258 :=
  of_decide_eq_true checkedBatch1255.2.2.2.1

theorem next1259 : fastNext 0 [0, 2, 4, 3, 1, 5, 7, 6] = [[[0], [2, 4], [3], [1, 5], [7], [6]], [[0], [2, 4], [3], [1], [5, 7], [6]], [[0], [2], [4], [3], [1, 5, 7], [6]], [[0, 2], [4], [3], [1, 5, 7], [6]], [[0, 2, 4], [3], [1, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch1255.2.2.2.2

end MarkedDeterminantCoverage0
