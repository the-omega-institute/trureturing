/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction62
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction62.checked1240
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1240 : List Schedule := []

def out1241 : List Schedule := []

def out1242 : List Schedule := []

def out1243 : List Schedule := []

def out1244 : List Schedule := []

private theorem checkedBatch1240 :
    (decide (fastSearch 7 11 [0, 5, 1, 2, 6, 4, 3, 7] = out1240) = true) ∧
    (decide (fastSearch 7 11 [0, 1, 5, 6, 4, 2, 3, 7] = out1241) = true) ∧
    (decide (fastSearch 7 11 [5, 1, 0, 6, 4, 2, 3, 7] = out1242) = true) ∧
    (decide (fastSearch 7 11 [5, 1, 0, 2, 4, 6, 7, 3] = out1243) = true) ∧
    (decide (fastSearch 7 11 [0, 1, 5, 6, 4, 2, 7, 3] = out1244) = true) := by decide +kernel

theorem checked1240 : fastSearch 7 11 [0, 5, 1, 2, 6, 4, 3, 7] = out1240 :=
  of_decide_eq_true checkedBatch1240.1

theorem checked1241 : fastSearch 7 11 [0, 1, 5, 6, 4, 2, 3, 7] = out1241 :=
  of_decide_eq_true checkedBatch1240.2.1

theorem checked1242 : fastSearch 7 11 [5, 1, 0, 6, 4, 2, 3, 7] = out1242 :=
  of_decide_eq_true checkedBatch1240.2.2.1

theorem checked1243 : fastSearch 7 11 [5, 1, 0, 2, 4, 6, 7, 3] = out1243 :=
  of_decide_eq_true checkedBatch1240.2.2.2.1

theorem checked1244 : fastSearch 7 11 [0, 1, 5, 6, 4, 2, 7, 3] = out1244 :=
  of_decide_eq_true checkedBatch1240.2.2.2.2

def out1245 : List Schedule := []

def out1247 : List Schedule := []

def out1248 : List Schedule := []

def out1249 : List Schedule := []

private theorem checkedBatch1245 :
    (decide (fastSearch 7 11 [5, 1, 0, 6, 4, 2, 7, 3] = out1245) = true) ∧
    (decide (fastNext 7 [0, 1, 5, 2, 4, 6, 3, 7] = [[[0, 1, 5], [2], [4], [6], [3], [7]],
      [[0, 1], [5], [2, 4], [6], [3], [7]],
      [[0], [1, 5], [2, 4], [6], [3], [7]],
      [[0, 1], [5], [2], [4, 6], [3], [7]],
      [[0], [1, 5], [2], [4, 6], [3], [7]],
      [[0], [1], [5], [2, 4, 6], [3], [7]],
      [[0, 1, 5], [2, 4, 6], [3], [7]],
      [[0, 1, 5], [2], [4], [6], [3, 7]],
      [[0], [1], [5], [2, 4, 6], [3, 7]],
      [[0, 1, 5], [2, 4, 6], [3, 7]]]) = true) ∧
    (decide (fastSearch 7 12 [0, 5, 2, 1, 4, 3, 7, 6] = out1247) = true) ∧
    (decide (fastSearch 7 12 [5, 2, 1, 0, 4, 3, 7, 6] = out1248) = true) ∧
    (decide (fastSearch 7 12 [2, 1, 0, 5, 4, 7, 6, 3] = out1249) = true) := by decide +kernel

theorem checked1245 : fastSearch 7 11 [5, 1, 0, 6, 4, 2, 7, 3] = out1245 :=
  of_decide_eq_true checkedBatch1245.1

theorem next1246 : fastNext 7 [0, 1, 5, 2, 4, 6, 3, 7] = [[[0, 1, 5], [2], [4], [6], [3], [7]], [[0, 1], [5], [2, 4], [6], [3], [7]], [[0], [1, 5], [2, 4], [6], [3], [7]], [[0, 1], [5], [2], [4, 6], [3], [7]], [[0], [1, 5], [2], [4, 6], [3], [7]], [[0], [1], [5], [2, 4, 6], [3], [7]], [[0, 1, 5], [2, 4, 6], [3], [7]], [[0, 1, 5], [2], [4], [6], [3, 7]], [[0], [1], [5], [2, 4, 6], [3, 7]], [[0, 1, 5], [2, 4, 6], [3, 7]]] :=
  of_decide_eq_true checkedBatch1245.2.1

theorem checked1247 : fastSearch 7 12 [0, 5, 2, 1, 4, 3, 7, 6] = out1247 :=
  of_decide_eq_true checkedBatch1245.2.2.1

theorem checked1248 : fastSearch 7 12 [5, 2, 1, 0, 4, 3, 7, 6] = out1248 :=
  of_decide_eq_true checkedBatch1245.2.2.2.1

theorem checked1249 : fastSearch 7 12 [2, 1, 0, 5, 4, 7, 6, 3] = out1249 :=
  of_decide_eq_true checkedBatch1245.2.2.2.2

def out1250 : List Schedule := []

def out1251 : List Schedule := []

def out1252 : List Schedule := []

def out1254 : List Schedule := []

private theorem checkedBatch1250 :
    (decide (fastSearch 7 12 [1, 0, 5, 2, 4, 7, 6, 3] = out1250) = true) ∧
    (decide (fastSearch 7 12 [0, 5, 2, 1, 4, 7, 6, 3] = out1251) = true) ∧
    (decide (fastSearch 7 12 [5, 2, 1, 0, 4, 7, 6, 3] = out1252) = true) ∧
    (decide (fastNext 7 [0, 1, 2, 5, 4, 3, 6, 7] = [[[0, 1, 2], [5], [4], [3], [6], [7]],
      [[0, 1], [2, 5], [4], [3], [6], [7]],
      [[0], [1, 2, 5], [4], [3], [6], [7]],
      [[0, 1], [2], [5], [4], [3, 6], [7]],
      [[0], [1, 2], [5], [4], [3, 6], [7]],
      [[0], [1], [2, 5], [4], [3, 6], [7]],
      [[0, 1, 2], [5], [4], [3], [6, 7]],
      [[0], [1, 2, 5], [4], [3], [6, 7]],
      [[0, 1, 2, 5], [4], [3], [6, 7]],
      [[0, 1, 2], [5], [4], [3, 6, 7]],
      [[0, 1], [2, 5], [4], [3, 6, 7]],
      [[0], [1, 2, 5], [4], [3, 6, 7]],
      [[0, 1, 2, 5], [4], [3, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 13 [2, 1, 0, 5, 4, 3, 6, 7] = out1254) = true) := by decide +kernel

theorem checked1250 : fastSearch 7 12 [1, 0, 5, 2, 4, 7, 6, 3] = out1250 :=
  of_decide_eq_true checkedBatch1250.1

theorem checked1251 : fastSearch 7 12 [0, 5, 2, 1, 4, 7, 6, 3] = out1251 :=
  of_decide_eq_true checkedBatch1250.2.1

theorem checked1252 : fastSearch 7 12 [5, 2, 1, 0, 4, 7, 6, 3] = out1252 :=
  of_decide_eq_true checkedBatch1250.2.2.1

theorem next1253 : fastNext 7 [0, 1, 2, 5, 4, 3, 6, 7] = [[[0, 1, 2], [5], [4], [3], [6], [7]], [[0, 1], [2, 5], [4], [3], [6], [7]], [[0], [1, 2, 5], [4], [3], [6], [7]], [[0, 1], [2], [5], [4], [3, 6], [7]], [[0], [1, 2], [5], [4], [3, 6], [7]], [[0], [1], [2, 5], [4], [3, 6], [7]], [[0, 1, 2], [5], [4], [3], [6, 7]], [[0], [1, 2, 5], [4], [3], [6, 7]], [[0, 1, 2, 5], [4], [3], [6, 7]], [[0, 1, 2], [5], [4], [3, 6, 7]], [[0, 1], [2, 5], [4], [3, 6, 7]], [[0], [1, 2, 5], [4], [3, 6, 7]], [[0, 1, 2, 5], [4], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch1250.2.2.2.1

theorem checked1254 : fastSearch 7 13 [2, 1, 0, 5, 4, 3, 6, 7] = out1254 :=
  of_decide_eq_true checkedBatch1250.2.2.2.2

def out1255 : List Schedule := []

def out1256 : List Schedule := []

def out1257 : List Schedule := []

def out1258 : List Schedule := []

def out1259 : List Schedule := []

private theorem checkedBatch1255 :
    (decide (fastSearch 7 13 [0, 5, 4, 3, 2, 1, 6, 7] = out1255) = true) ∧
    (decide (fastSearch 7 13 [5, 4, 3, 2, 1, 0, 6, 7] = out1256) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 2, 4, 0, 6, 5, 7] = out1257) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 2, 0, 6, 4, 5, 7] = out1258) = true) ∧
    (decide (fastSearch 7 11 [1, 3, 2, 6, 4, 0, 5, 7] = out1259) = true) := by decide +kernel

theorem checked1255 : fastSearch 7 13 [0, 5, 4, 3, 2, 1, 6, 7] = out1255 :=
  of_decide_eq_true checkedBatch1255.1

theorem checked1256 : fastSearch 7 13 [5, 4, 3, 2, 1, 0, 6, 7] = out1256 :=
  of_decide_eq_true checkedBatch1255.2.1

theorem checked1257 : fastSearch 7 11 [3, 1, 2, 4, 0, 6, 5, 7] = out1257 :=
  of_decide_eq_true checkedBatch1255.2.2.1

theorem checked1258 : fastSearch 7 11 [3, 1, 2, 0, 6, 4, 5, 7] = out1258 :=
  of_decide_eq_true checkedBatch1255.2.2.2.1

theorem checked1259 : fastSearch 7 11 [1, 3, 2, 6, 4, 0, 5, 7] = out1259 :=
  of_decide_eq_true checkedBatch1255.2.2.2.2

end MarkedDeterminantCoverage7
