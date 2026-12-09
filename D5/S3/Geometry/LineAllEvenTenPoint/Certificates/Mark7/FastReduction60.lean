/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction60
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction60.checked1200
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1200 : List Schedule := []

def out1201 : List Schedule := []

def out1202 : List Schedule := []

def out1203 : List Schedule := []

def out1204 : List Schedule := []

private theorem checkedBatch1200 :
    (decide (fastSearch 7 12 [3, 1, 0, 2, 5, 4, 7, 6] = out1200) = true) ∧
    (decide (fastSearch 7 12 [3, 1, 0, 2, 5, 7, 6, 4] = out1201) = true) ∧
    (decide (fastSearch 7 12 [1, 0, 3, 5, 2, 7, 6, 4] = out1202) = true) ∧
    (decide (fastSearch 7 12 [0, 3, 1, 5, 2, 7, 6, 4] = out1203) = true) ∧
    (decide (fastSearch 7 12 [3, 1, 0, 5, 2, 7, 6, 4] = out1204) = true) := by decide +kernel

theorem checked1200 : fastSearch 7 12 [3, 1, 0, 2, 5, 4, 7, 6] = out1200 :=
  of_decide_eq_true checkedBatch1200.1

theorem checked1201 : fastSearch 7 12 [3, 1, 0, 2, 5, 7, 6, 4] = out1201 :=
  of_decide_eq_true checkedBatch1200.2.1

theorem checked1202 : fastSearch 7 12 [1, 0, 3, 5, 2, 7, 6, 4] = out1202 :=
  of_decide_eq_true checkedBatch1200.2.2.1

theorem checked1203 : fastSearch 7 12 [0, 3, 1, 5, 2, 7, 6, 4] = out1203 :=
  of_decide_eq_true checkedBatch1200.2.2.2.1

theorem checked1204 : fastSearch 7 12 [3, 1, 0, 5, 2, 7, 6, 4] = out1204 :=
  of_decide_eq_true checkedBatch1200.2.2.2.2

def out1206 : List Schedule := []

def out1207 : List Schedule := []

def out1208 : List Schedule := []

def out1209 : List Schedule := []

private theorem checkedBatch1205 :
    (decide (fastNext 7 [0, 1, 3, 2, 5, 4, 6, 7] = [[[0, 1, 3], [2], [5], [4], [6], [7]],
      [[0, 1], [3], [2, 5], [4], [6], [7]],
      [[0], [1, 3], [2, 5], [4], [6], [7]],
      [[0, 1], [3], [2], [5], [4, 6], [7]],
      [[0], [1, 3], [2], [5], [4, 6], [7]],
      [[0], [1], [3], [2, 5], [4, 6], [7]],
      [[0, 1, 3], [2, 5], [4, 6], [7]],
      [[0, 1, 3], [2], [5], [4], [6, 7]],
      [[0, 1, 3], [2], [5], [4, 6, 7]],
      [[0, 1], [3], [2, 5], [4, 6, 7]],
      [[0], [1, 3], [2, 5], [4, 6, 7]],
      [[0, 1, 3], [2, 5], [4, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [5, 1, 4, 0, 2, 3, 6, 7] = out1206) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 4, 0, 3, 2, 6, 7] = out1207) = true) ∧
    (decide (fastSearch 7 10 [5, 1, 0, 4, 2, 6, 3, 7] = out1208) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 0, 4, 6, 3, 2, 7] = out1209) = true) := by decide +kernel

theorem next1205 : fastNext 7 [0, 1, 3, 2, 5, 4, 6, 7] = [[[0, 1, 3], [2], [5], [4], [6], [7]], [[0, 1], [3], [2, 5], [4], [6], [7]], [[0], [1, 3], [2, 5], [4], [6], [7]], [[0, 1], [3], [2], [5], [4, 6], [7]], [[0], [1, 3], [2], [5], [4, 6], [7]], [[0], [1], [3], [2, 5], [4, 6], [7]], [[0, 1, 3], [2, 5], [4, 6], [7]], [[0, 1, 3], [2], [5], [4], [6, 7]], [[0, 1, 3], [2], [5], [4, 6, 7]], [[0, 1], [3], [2, 5], [4, 6, 7]], [[0], [1, 3], [2, 5], [4, 6, 7]], [[0, 1, 3], [2, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch1205.1

theorem checked1206 : fastSearch 7 10 [5, 1, 4, 0, 2, 3, 6, 7] = out1206 :=
  of_decide_eq_true checkedBatch1205.2.1

theorem checked1207 : fastSearch 7 10 [1, 5, 4, 0, 3, 2, 6, 7] = out1207 :=
  of_decide_eq_true checkedBatch1205.2.2.1

theorem checked1208 : fastSearch 7 10 [5, 1, 0, 4, 2, 6, 3, 7] = out1208 :=
  of_decide_eq_true checkedBatch1205.2.2.2.1

theorem checked1209 : fastSearch 7 10 [1, 5, 0, 4, 6, 3, 2, 7] = out1209 :=
  of_decide_eq_true checkedBatch1205.2.2.2.2

def out1210 : List Schedule := []

def out1211 : List Schedule := []

def out1212 : List Schedule := []

def out1213 : List Schedule := []

def out1214 : List Schedule := []

private theorem checkedBatch1210 :
    (decide (fastSearch 7 10 [5, 1, 4, 0, 6, 3, 2, 7] = out1210) = true) ∧
    (decide (fastSearch 7 10 [5, 1, 4, 0, 3, 2, 7, 6] = out1211) = true) ∧
    (decide (fastSearch 7 10 [5, 1, 4, 0, 2, 7, 6, 3] = out1212) = true) ∧
    (decide (fastSearch 7 10 [5, 1, 0, 4, 7, 6, 3, 2] = out1213) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 4, 0, 7, 6, 3, 2] = out1214) = true) := by decide +kernel

theorem checked1210 : fastSearch 7 10 [5, 1, 4, 0, 6, 3, 2, 7] = out1210 :=
  of_decide_eq_true checkedBatch1210.1

theorem checked1211 : fastSearch 7 10 [5, 1, 4, 0, 3, 2, 7, 6] = out1211 :=
  of_decide_eq_true checkedBatch1210.2.1

theorem checked1212 : fastSearch 7 10 [5, 1, 4, 0, 2, 7, 6, 3] = out1212 :=
  of_decide_eq_true checkedBatch1210.2.2.1

theorem checked1213 : fastSearch 7 10 [5, 1, 0, 4, 7, 6, 3, 2] = out1213 :=
  of_decide_eq_true checkedBatch1210.2.2.2.1

theorem checked1214 : fastSearch 7 10 [1, 5, 4, 0, 7, 6, 3, 2] = out1214 :=
  of_decide_eq_true checkedBatch1210.2.2.2.2

def out1215 : List Schedule := []

def out1217 : List Schedule := []

def out1218 : List Schedule := []

def out1219 : List Schedule := []

private theorem checkedBatch1215 :
    (decide (fastSearch 7 10 [5, 1, 4, 0, 7, 6, 3, 2] = out1215) = true) ∧
    (decide (fastNext 7 [1, 5, 0, 4, 2, 3, 6, 7] = [[[1, 5], [0, 4], [2], [3], [6], [7]],
      [[1, 5], [0], [4], [2, 3], [6], [7]],
      [[1], [5], [0, 4], [2, 3], [6], [7]],
      [[1, 5], [0], [4], [2], [3, 6], [7]],
      [[1], [5], [0, 4], [2], [3, 6], [7]],
      [[1], [5], [0], [4], [2, 3, 6], [7]],
      [[1, 5], [0, 4], [2, 3, 6], [7]],
      [[1, 5], [0, 4], [2, 3], [6, 7]],
      [[1, 5], [0, 4], [2], [3, 6, 7]],
      [[1, 5], [0], [4], [2, 3, 6, 7]],
      [[1], [5], [0, 4], [2, 3, 6, 7]],
      [[1, 5], [0, 4], [2, 3, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [1, 5, 0, 2, 4, 6, 3, 7] = out1217) = true) ∧
    (decide (fastSearch 7 11 [1, 0, 5, 4, 2, 6, 3, 7] = out1218) = true) ∧
    (decide (fastSearch 7 11 [1, 5, 0, 4, 2, 7, 6, 3] = out1219) = true) := by decide +kernel

theorem checked1215 : fastSearch 7 10 [5, 1, 4, 0, 7, 6, 3, 2] = out1215 :=
  of_decide_eq_true checkedBatch1215.1

theorem next1216 : fastNext 7 [1, 5, 0, 4, 2, 3, 6, 7] = [[[1, 5], [0, 4], [2], [3], [6], [7]], [[1, 5], [0], [4], [2, 3], [6], [7]], [[1], [5], [0, 4], [2, 3], [6], [7]], [[1, 5], [0], [4], [2], [3, 6], [7]], [[1], [5], [0, 4], [2], [3, 6], [7]], [[1], [5], [0], [4], [2, 3, 6], [7]], [[1, 5], [0, 4], [2, 3, 6], [7]], [[1, 5], [0, 4], [2, 3], [6, 7]], [[1, 5], [0, 4], [2], [3, 6, 7]], [[1, 5], [0], [4], [2, 3, 6, 7]], [[1], [5], [0, 4], [2, 3, 6, 7]], [[1, 5], [0, 4], [2, 3, 6, 7]]] :=
  of_decide_eq_true checkedBatch1215.2.1

theorem checked1217 : fastSearch 7 11 [1, 5, 0, 2, 4, 6, 3, 7] = out1217 :=
  of_decide_eq_true checkedBatch1215.2.2.1

theorem checked1218 : fastSearch 7 11 [1, 0, 5, 4, 2, 6, 3, 7] = out1218 :=
  of_decide_eq_true checkedBatch1215.2.2.2.1

theorem checked1219 : fastSearch 7 11 [1, 5, 0, 4, 2, 7, 6, 3] = out1219 :=
  of_decide_eq_true checkedBatch1215.2.2.2.2

end MarkedDeterminantCoverage7
