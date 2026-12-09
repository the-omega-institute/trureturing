/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction58
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction58.checked1160
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1160 : List Schedule := []

def out1161 : List Schedule := []

def out1162 : List Schedule := []

def out1163 : List Schedule := []

def out1164 : List Schedule := []

private theorem checkedBatch1160 :
    (decide (fastSearch 7 10 [1, 0, 5, 3, 6, 4, 2, 7] = out1160) = true) ∧
    (decide (fastSearch 7 10 [1, 0, 3, 6, 5, 4, 2, 7] = out1161) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 3, 0, 6, 2, 7, 4] = out1162) = true) ∧
    (decide (fastSearch 7 10 [1, 0, 6, 5, 3, 2, 7, 4] = out1163) = true) ∧
    (decide (fastSearch 7 10 [1, 6, 5, 3, 0, 2, 7, 4] = out1164) = true) := by decide +kernel

theorem checked1160 : fastSearch 7 10 [1, 0, 5, 3, 6, 4, 2, 7] = out1160 :=
  of_decide_eq_true checkedBatch1160.1

theorem checked1161 : fastSearch 7 10 [1, 0, 3, 6, 5, 4, 2, 7] = out1161 :=
  of_decide_eq_true checkedBatch1160.2.1

theorem checked1162 : fastSearch 7 10 [1, 5, 3, 0, 6, 2, 7, 4] = out1162 :=
  of_decide_eq_true checkedBatch1160.2.2.1

theorem checked1163 : fastSearch 7 10 [1, 0, 6, 5, 3, 2, 7, 4] = out1163 :=
  of_decide_eq_true checkedBatch1160.2.2.2.1

theorem checked1164 : fastSearch 7 10 [1, 6, 5, 3, 0, 2, 7, 4] = out1164 :=
  of_decide_eq_true checkedBatch1160.2.2.2.2

def out1165 : List Schedule := []

def out1166 : List Schedule := []

def out1167 : List Schedule := []

def out1168 : List Schedule := []

private theorem checkedBatch1165 :
    (decide (fastSearch 7 10 [1, 5, 3, 0, 6, 7, 4, 2] = out1165) = true) ∧
    (decide (fastSearch 7 10 [1, 3, 0, 6, 5, 7, 4, 2] = out1166) = true) ∧
    (decide (fastSearch 7 10 [1, 0, 6, 5, 3, 7, 4, 2] = out1167) = true) ∧
    (decide (fastSearch 7 10 [1, 6, 5, 3, 0, 7, 4, 2] = out1168) = true) ∧
    (decide (fastNext 7 [1, 0, 3, 5, 6, 2, 4, 7] = [[[1], [0, 3, 5], [6], [2], [4], [7]],
      [[1], [0, 3], [5, 6], [2], [4], [7]],
      [[1], [0], [3, 5, 6], [2], [4], [7]],
      [[1], [0, 3], [5], [6], [2, 4], [7]],
      [[1], [0], [3, 5], [6], [2, 4], [7]],
      [[1], [0], [3], [5, 6], [2, 4], [7]],
      [[1], [0, 3, 5], [6], [2], [4, 7]],
      [[1], [0], [3, 5, 6], [2], [4, 7]],
      [[1], [0, 3, 5, 6], [2], [4, 7]],
      [[1], [0, 3, 5], [6], [2, 4, 7]],
      [[1], [0, 3], [5, 6], [2, 4, 7]],
      [[1], [0], [3, 5, 6], [2, 4, 7]],
      [[1], [0, 3, 5, 6], [2, 4, 7]]]) = true) := by decide +kernel

theorem checked1165 : fastSearch 7 10 [1, 5, 3, 0, 6, 7, 4, 2] = out1165 :=
  of_decide_eq_true checkedBatch1165.1

theorem checked1166 : fastSearch 7 10 [1, 3, 0, 6, 5, 7, 4, 2] = out1166 :=
  of_decide_eq_true checkedBatch1165.2.1

theorem checked1167 : fastSearch 7 10 [1, 0, 6, 5, 3, 7, 4, 2] = out1167 :=
  of_decide_eq_true checkedBatch1165.2.2.1

theorem checked1168 : fastSearch 7 10 [1, 6, 5, 3, 0, 7, 4, 2] = out1168 :=
  of_decide_eq_true checkedBatch1165.2.2.2.1

theorem next1169 : fastNext 7 [1, 0, 3, 5, 6, 2, 4, 7] = [[[1], [0, 3, 5], [6], [2], [4], [7]], [[1], [0, 3], [5, 6], [2], [4], [7]], [[1], [0], [3, 5, 6], [2], [4], [7]], [[1], [0, 3], [5], [6], [2, 4], [7]], [[1], [0], [3, 5], [6], [2, 4], [7]], [[1], [0], [3], [5, 6], [2, 4], [7]], [[1], [0, 3, 5], [6], [2], [4, 7]], [[1], [0], [3, 5, 6], [2], [4, 7]], [[1], [0, 3, 5, 6], [2], [4, 7]], [[1], [0, 3, 5], [6], [2, 4, 7]], [[1], [0, 3], [5, 6], [2, 4, 7]], [[1], [0], [3, 5, 6], [2, 4, 7]], [[1], [0, 3, 5, 6], [2, 4, 7]]] :=
  of_decide_eq_true checkedBatch1165.2.2.2.2

def out1170 : List Schedule := []

def out1171 : List Schedule := []

def out1172 : List Schedule := []

def out1173 : List Schedule := []

def out1174 : List Schedule := []

private theorem checkedBatch1170 :
    (decide (fastSearch 7 10 [3, 0, 1, 6, 5, 2, 4, 7] = out1170) = true) ∧
    (decide (fastSearch 7 10 [0, 3, 6, 5, 1, 2, 4, 7] = out1171) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 1, 5, 6, 4, 2, 7] = out1172) = true) ∧
    (decide (fastSearch 7 10 [0, 3, 5, 1, 6, 4, 2, 7] = out1173) = true) ∧
    (decide (fastSearch 7 10 [0, 3, 1, 6, 5, 4, 2, 7] = out1174) = true) := by decide +kernel

theorem checked1170 : fastSearch 7 10 [3, 0, 1, 6, 5, 2, 4, 7] = out1170 :=
  of_decide_eq_true checkedBatch1170.1

theorem checked1171 : fastSearch 7 10 [0, 3, 6, 5, 1, 2, 4, 7] = out1171 :=
  of_decide_eq_true checkedBatch1170.2.1

theorem checked1172 : fastSearch 7 10 [3, 0, 1, 5, 6, 4, 2, 7] = out1172 :=
  of_decide_eq_true checkedBatch1170.2.2.1

theorem checked1173 : fastSearch 7 10 [0, 3, 5, 1, 6, 4, 2, 7] = out1173 :=
  of_decide_eq_true checkedBatch1170.2.2.2.1

theorem checked1174 : fastSearch 7 10 [0, 3, 1, 6, 5, 4, 2, 7] = out1174 :=
  of_decide_eq_true checkedBatch1170.2.2.2.2

def out1175 : List Schedule := []

def out1176 : List Schedule := []

def out1177 : List Schedule := []

def out1178 : List Schedule := []

def out1179 : List Schedule := []

private theorem checkedBatch1175 :
    (decide (fastSearch 7 10 [3, 0, 6, 5, 1, 4, 2, 7] = out1175) = true) ∧
    (decide (fastSearch 7 10 [0, 3, 6, 5, 1, 2, 7, 4] = out1176) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 5, 1, 6, 7, 4, 2] = out1177) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 1, 6, 5, 7, 4, 2] = out1178) = true) ∧
    (decide (fastSearch 7 10 [0, 3, 6, 5, 1, 7, 4, 2] = out1179) = true) := by decide +kernel

theorem checked1175 : fastSearch 7 10 [3, 0, 6, 5, 1, 4, 2, 7] = out1175 :=
  of_decide_eq_true checkedBatch1175.1

theorem checked1176 : fastSearch 7 10 [0, 3, 6, 5, 1, 2, 7, 4] = out1176 :=
  of_decide_eq_true checkedBatch1175.2.1

theorem checked1177 : fastSearch 7 10 [3, 0, 5, 1, 6, 7, 4, 2] = out1177 :=
  of_decide_eq_true checkedBatch1175.2.2.1

theorem checked1178 : fastSearch 7 10 [3, 0, 1, 6, 5, 7, 4, 2] = out1178 :=
  of_decide_eq_true checkedBatch1175.2.2.2.1

theorem checked1179 : fastSearch 7 10 [0, 3, 6, 5, 1, 7, 4, 2] = out1179 :=
  of_decide_eq_true checkedBatch1175.2.2.2.2

end MarkedDeterminantCoverage7
