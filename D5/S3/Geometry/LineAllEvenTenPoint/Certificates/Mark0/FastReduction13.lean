/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction13
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction13.checked260
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out260 : List Schedule := []

def out262 : List Schedule := []

def out263 : List Schedule := []

def out264 : List Schedule := []

private theorem checkedBatch260 :
    (decide (fastSearch 0 11 [4, 1, 0, 5, 3, 7, 2, 6] = out260) = true) ∧
    (decide (fastNext 0 [0, 1, 4, 3, 5, 2, 7, 6] = [[[0], [1, 4], [3, 5], [2], [7], [6]],
      [[0], [1, 4], [3], [5], [2, 7], [6]],
      [[0], [1], [4], [3, 5], [2, 7], [6]],
      [[0, 1, 4], [3, 5], [2, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 12 [4, 1, 0, 3, 5, 2, 7, 6] = out262) = true) ∧
    (decide (fastSearch 0 12 [0, 1, 4, 3, 2, 7, 6, 5] = out263) = true) ∧
    (decide (fastSearch 0 12 [1, 0, 4, 3, 2, 7, 6, 5] = out264) = true) := by decide +kernel

theorem checked260 : fastSearch 0 11 [4, 1, 0, 5, 3, 7, 2, 6] = out260 :=
  of_decide_eq_true checkedBatch260.1

theorem next261 : fastNext 0 [0, 1, 4, 3, 5, 2, 7, 6] = [[[0], [1, 4], [3, 5], [2], [7], [6]], [[0], [1, 4], [3], [5], [2, 7], [6]], [[0], [1], [4], [3, 5], [2, 7], [6]], [[0, 1, 4], [3, 5], [2, 7], [6]]] :=
  of_decide_eq_true checkedBatch260.2.1

theorem checked262 : fastSearch 0 12 [4, 1, 0, 3, 5, 2, 7, 6] = out262 :=
  of_decide_eq_true checkedBatch260.2.2.1

theorem checked263 : fastSearch 0 12 [0, 1, 4, 3, 2, 7, 6, 5] = out263 :=
  of_decide_eq_true checkedBatch260.2.2.2.1

theorem checked264 : fastSearch 0 12 [1, 0, 4, 3, 2, 7, 6, 5] = out264 :=
  of_decide_eq_true checkedBatch260.2.2.2.2

def out265 : List Schedule := []

def out266 : List Schedule := []

def out267 : List Schedule := []

def out269 : List Schedule := []

private theorem checkedBatch265 :
    (decide (fastSearch 0 12 [4, 1, 0, 3, 2, 7, 6, 5] = out265) = true) ∧
    (decide (fastSearch 0 12 [1, 0, 4, 3, 7, 6, 5, 2] = out266) = true) ∧
    (decide (fastSearch 0 12 [4, 1, 0, 3, 7, 6, 5, 2] = out267) = true) ∧
    (decide (fastNext 0 [0, 1, 4, 3, 2, 5, 6, 7] = [[[0], [1, 4], [3], [2, 5], [6], [7]],
      [[0], [1, 4], [3], [2], [5, 6], [7]],
      [[0], [1], [4], [3], [2, 5, 6], [7]],
      [[0, 1], [4], [3], [2, 5, 6], [7]],
      [[0, 1, 4], [3], [2, 5, 6], [7]],
      [[0], [1, 4], [3], [2], [5], [6, 7]],
      [[0], [1], [4], [3], [2, 5], [6, 7]],
      [[0, 1, 4], [3], [2, 5], [6, 7]],
      [[0], [1], [4], [3], [2], [5, 6, 7]],
      [[0, 1], [4], [3], [2], [5, 6, 7]],
      [[0, 1, 4], [3], [2], [5, 6, 7]],
      [[0, 1], [4], [3], [2, 5, 6, 7]],
      [[0, 1, 4], [3], [2, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 0 13 [1, 0, 4, 3, 2, 5, 6, 7] = out269) = true) := by decide +kernel

theorem checked265 : fastSearch 0 12 [4, 1, 0, 3, 2, 7, 6, 5] = out265 :=
  of_decide_eq_true checkedBatch265.1

theorem checked266 : fastSearch 0 12 [1, 0, 4, 3, 7, 6, 5, 2] = out266 :=
  of_decide_eq_true checkedBatch265.2.1

theorem checked267 : fastSearch 0 12 [4, 1, 0, 3, 7, 6, 5, 2] = out267 :=
  of_decide_eq_true checkedBatch265.2.2.1

theorem next268 : fastNext 0 [0, 1, 4, 3, 2, 5, 6, 7] = [[[0], [1, 4], [3], [2, 5], [6], [7]], [[0], [1, 4], [3], [2], [5, 6], [7]], [[0], [1], [4], [3], [2, 5, 6], [7]], [[0, 1], [4], [3], [2, 5, 6], [7]], [[0, 1, 4], [3], [2, 5, 6], [7]], [[0], [1, 4], [3], [2], [5], [6, 7]], [[0], [1], [4], [3], [2, 5], [6, 7]], [[0, 1, 4], [3], [2, 5], [6, 7]], [[0], [1], [4], [3], [2], [5, 6, 7]], [[0, 1], [4], [3], [2], [5, 6, 7]], [[0, 1, 4], [3], [2], [5, 6, 7]], [[0, 1], [4], [3], [2, 5, 6, 7]], [[0, 1, 4], [3], [2, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch265.2.2.2.1

theorem checked269 : fastSearch 0 13 [1, 0, 4, 3, 2, 5, 6, 7] = out269 :=
  of_decide_eq_true checkedBatch265.2.2.2.2

def out270 : List Schedule := []

def out271 : List Schedule := []

def out272 : List Schedule := []

def out273 : List Schedule := []

def out274 : List Schedule := []

private theorem checkedBatch270 :
    (decide (fastSearch 0 13 [4, 3, 2, 1, 0, 5, 6, 7] = out270) = true) ∧
    (decide (fastSearch 0 11 [0, 5, 2, 3, 4, 1, 6, 7] = out271) = true) ∧
    (decide (fastSearch 0 11 [0, 5, 2, 3, 1, 6, 4, 7] = out272) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 5, 3, 6, 4, 1, 7] = out273) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 5, 3, 6, 4, 1, 7] = out274) = true) := by decide +kernel

theorem checked270 : fastSearch 0 13 [4, 3, 2, 1, 0, 5, 6, 7] = out270 :=
  of_decide_eq_true checkedBatch270.1

theorem checked271 : fastSearch 0 11 [0, 5, 2, 3, 4, 1, 6, 7] = out271 :=
  of_decide_eq_true checkedBatch270.2.1

theorem checked272 : fastSearch 0 11 [0, 5, 2, 3, 1, 6, 4, 7] = out272 :=
  of_decide_eq_true checkedBatch270.2.2.1

theorem checked273 : fastSearch 0 11 [0, 2, 5, 3, 6, 4, 1, 7] = out273 :=
  of_decide_eq_true checkedBatch270.2.2.2.1

theorem checked274 : fastSearch 0 11 [2, 0, 5, 3, 6, 4, 1, 7] = out274 :=
  of_decide_eq_true checkedBatch270.2.2.2.2

def out275 : List Schedule := []

def out276 : List Schedule := []

def out277 : List Schedule := []

def out278 : List Schedule := []

def out279 : List Schedule := []

private theorem checkedBatch275 :
    (decide (fastSearch 0 11 [5, 2, 0, 3, 6, 4, 1, 7] = out275) = true) ∧
    (decide (fastSearch 0 11 [0, 5, 2, 3, 1, 4, 7, 6] = out276) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 5, 3, 4, 1, 7, 6] = out277) = true) ∧
    (decide (fastSearch 0 11 [5, 2, 0, 3, 4, 1, 7, 6] = out278) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 5, 3, 1, 7, 6, 4] = out279) = true) := by decide +kernel

theorem checked275 : fastSearch 0 11 [5, 2, 0, 3, 6, 4, 1, 7] = out275 :=
  of_decide_eq_true checkedBatch275.1

theorem checked276 : fastSearch 0 11 [0, 5, 2, 3, 1, 4, 7, 6] = out276 :=
  of_decide_eq_true checkedBatch275.2.1

theorem checked277 : fastSearch 0 11 [0, 2, 5, 3, 4, 1, 7, 6] = out277 :=
  of_decide_eq_true checkedBatch275.2.2.1

theorem checked278 : fastSearch 0 11 [5, 2, 0, 3, 4, 1, 7, 6] = out278 :=
  of_decide_eq_true checkedBatch275.2.2.2.1

theorem checked279 : fastSearch 0 11 [0, 2, 5, 3, 1, 7, 6, 4] = out279 :=
  of_decide_eq_true checkedBatch275.2.2.2.2

end MarkedDeterminantCoverage0
