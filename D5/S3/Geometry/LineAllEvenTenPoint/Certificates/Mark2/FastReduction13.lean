/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction13
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction13.checked260
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out260 : List Schedule := []

def out261 : List Schedule := []

def out262 : List Schedule := []

def out264 : List Schedule := []

private theorem checkedBatch260 :
    (decide (fastSearch 2 11 [1, 4, 2, 0, 6, 7, 5, 3] = out260) = true) ∧
    (decide (fastSearch 2 11 [1, 0, 6, 4, 2, 7, 5, 3] = out261) = true) ∧
    (decide (fastSearch 2 11 [1, 6, 4, 2, 0, 7, 5, 3] = out262) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 4, 6, 3, 5, 7] = [[[1], [0, 2, 4], [6], [3], [5], [7]],
      [[1], [0], [2], [4, 6], [3, 5], [7]],
      [[1], [0, 2, 4, 6], [3, 5], [7]],
      [[1], [0], [2], [4, 6], [3], [5, 7]],
      [[1], [0, 2, 4, 6], [3], [5, 7]],
      [[1], [0], [2], [4], [6], [3, 5, 7]],
      [[1], [0, 2], [4], [6], [3, 5, 7]],
      [[1], [0], [2, 4], [6], [3, 5, 7]],
      [[1], [0, 2, 4], [6], [3, 5, 7]],
      [[1], [0], [2, 4, 6], [3, 5, 7]],
      [[1], [0, 2, 4, 6], [3, 5, 7]]]) = true) ∧
    (decide (fastSearch 2 12 [4, 2, 1, 0, 6, 3, 5, 7] = out264) = true) := by decide +kernel

theorem checked260 : fastSearch 2 11 [1, 4, 2, 0, 6, 7, 5, 3] = out260 :=
  of_decide_eq_true checkedBatch260.1

theorem checked261 : fastSearch 2 11 [1, 0, 6, 4, 2, 7, 5, 3] = out261 :=
  of_decide_eq_true checkedBatch260.2.1

theorem checked262 : fastSearch 2 11 [1, 6, 4, 2, 0, 7, 5, 3] = out262 :=
  of_decide_eq_true checkedBatch260.2.2.1

theorem next263 : fastNext 2 [1, 0, 2, 4, 6, 3, 5, 7] = [[[1], [0, 2, 4], [6], [3], [5], [7]], [[1], [0], [2], [4, 6], [3, 5], [7]], [[1], [0, 2, 4, 6], [3, 5], [7]], [[1], [0], [2], [4, 6], [3], [5, 7]], [[1], [0, 2, 4, 6], [3], [5, 7]], [[1], [0], [2], [4], [6], [3, 5, 7]], [[1], [0, 2], [4], [6], [3, 5, 7]], [[1], [0], [2, 4], [6], [3, 5, 7]], [[1], [0, 2, 4], [6], [3, 5, 7]], [[1], [0], [2, 4, 6], [3, 5, 7]], [[1], [0, 2, 4, 6], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch260.2.2.2.1

theorem checked264 : fastSearch 2 12 [4, 2, 1, 0, 6, 3, 5, 7] = out264 :=
  of_decide_eq_true checkedBatch260.2.2.2.2

def out265 : List Schedule := []

def out266 : List Schedule := []

def out267 : List Schedule := []

def out268 : List Schedule := []

def out269 : List Schedule := []

private theorem checkedBatch265 :
    (decide (fastSearch 2 12 [4, 2, 1, 0, 3, 6, 7, 5] = out265) = true) ∧
    (decide (fastSearch 2 11 [6, 4, 2, 1, 0, 3, 7, 5] = out266) = true) ∧
    (decide (fastSearch 2 11 [1, 0, 2, 4, 6, 7, 3, 5] = out267) = true) ∧
    (decide (fastSearch 2 11 [4, 2, 1, 0, 6, 7, 3, 5] = out268) = true) ∧
    (decide (fastSearch 2 10 [0, 6, 2, 1, 4, 7, 3, 5] = out269) = true) := by decide +kernel

theorem checked265 : fastSearch 2 12 [4, 2, 1, 0, 3, 6, 7, 5] = out265 :=
  of_decide_eq_true checkedBatch265.1

theorem checked266 : fastSearch 2 11 [6, 4, 2, 1, 0, 3, 7, 5] = out266 :=
  of_decide_eq_true checkedBatch265.2.1

theorem checked267 : fastSearch 2 11 [1, 0, 2, 4, 6, 7, 3, 5] = out267 :=
  of_decide_eq_true checkedBatch265.2.2.1

theorem checked268 : fastSearch 2 11 [4, 2, 1, 0, 6, 7, 3, 5] = out268 :=
  of_decide_eq_true checkedBatch265.2.2.2.1

theorem checked269 : fastSearch 2 10 [0, 6, 2, 1, 4, 7, 3, 5] = out269 :=
  of_decide_eq_true checkedBatch265.2.2.2.2

def out270 : List Schedule := []

def out271 : List Schedule := []

def out272 : List Schedule := []

def out273 : List Schedule := []

def out274 : List Schedule := []

private theorem checkedBatch270 :
    (decide (fastSearch 2 10 [1, 0, 2, 6, 7, 4, 3, 5] = out270) = true) ∧
    (decide (fastSearch 2 10 [6, 2, 1, 0, 7, 4, 3, 5] = out271) = true) ∧
    (decide (fastSearch 2 10 [1, 0, 2, 6, 4, 7, 5, 3] = out272) = true) ∧
    (decide (fastSearch 2 10 [6, 2, 1, 0, 4, 7, 5, 3] = out273) = true) ∧
    (decide (fastSearch 2 10 [0, 1, 2, 6, 7, 4, 5, 3] = out274) = true) := by decide +kernel

theorem checked270 : fastSearch 2 10 [1, 0, 2, 6, 7, 4, 3, 5] = out270 :=
  of_decide_eq_true checkedBatch270.1

theorem checked271 : fastSearch 2 10 [6, 2, 1, 0, 7, 4, 3, 5] = out271 :=
  of_decide_eq_true checkedBatch270.2.1

theorem checked272 : fastSearch 2 10 [1, 0, 2, 6, 4, 7, 5, 3] = out272 :=
  of_decide_eq_true checkedBatch270.2.2.1

theorem checked273 : fastSearch 2 10 [6, 2, 1, 0, 4, 7, 5, 3] = out273 :=
  of_decide_eq_true checkedBatch270.2.2.2.1

theorem checked274 : fastSearch 2 10 [0, 1, 2, 6, 7, 4, 5, 3] = out274 :=
  of_decide_eq_true checkedBatch270.2.2.2.2

def out275 : List Schedule := []

def out276 : List Schedule := []

def out277 : List Schedule := []

def out278 : List Schedule := []

private theorem checkedBatch275 :
    (decide (fastSearch 2 10 [2, 1, 0, 6, 7, 4, 5, 3] = out275) = true) ∧
    (decide (fastSearch 2 10 [1, 0, 6, 2, 7, 4, 5, 3] = out276) = true) ∧
    (decide (fastSearch 2 10 [0, 6, 2, 1, 7, 4, 5, 3] = out277) = true) ∧
    (decide (fastSearch 2 10 [6, 2, 1, 0, 7, 4, 5, 3] = out278) = true) ∧
    (decide (fastNext 2 [0, 1, 2, 6, 4, 7, 3, 5] = [[[0], [1, 2, 6], [4], [7], [3], [5]],
      [[0, 1], [2], [6], [4, 7], [3], [5]],
      [[0, 1, 2, 6], [4, 7], [3], [5]],
      [[0, 1], [2], [6], [4], [7], [3, 5]],
      [[0, 1, 2, 6], [4], [7], [3, 5]],
      [[0], [1], [2], [6], [4, 7], [3, 5]],
      [[0, 1, 2], [6], [4, 7], [3, 5]],
      [[0, 1], [2, 6], [4, 7], [3, 5]],
      [[0], [1, 2, 6], [4, 7], [3, 5]],
      [[0, 1, 2, 6], [4, 7], [3, 5]]]) = true) := by decide +kernel

theorem checked275 : fastSearch 2 10 [2, 1, 0, 6, 7, 4, 5, 3] = out275 :=
  of_decide_eq_true checkedBatch275.1

theorem checked276 : fastSearch 2 10 [1, 0, 6, 2, 7, 4, 5, 3] = out276 :=
  of_decide_eq_true checkedBatch275.2.1

theorem checked277 : fastSearch 2 10 [0, 6, 2, 1, 7, 4, 5, 3] = out277 :=
  of_decide_eq_true checkedBatch275.2.2.1

theorem checked278 : fastSearch 2 10 [6, 2, 1, 0, 7, 4, 5, 3] = out278 :=
  of_decide_eq_true checkedBatch275.2.2.2.1

theorem next279 : fastNext 2 [0, 1, 2, 6, 4, 7, 3, 5] = [[[0], [1, 2, 6], [4], [7], [3], [5]], [[0, 1], [2], [6], [4, 7], [3], [5]], [[0, 1, 2, 6], [4, 7], [3], [5]], [[0, 1], [2], [6], [4], [7], [3, 5]], [[0, 1, 2, 6], [4], [7], [3, 5]], [[0], [1], [2], [6], [4, 7], [3, 5]], [[0, 1, 2], [6], [4, 7], [3, 5]], [[0, 1], [2, 6], [4, 7], [3, 5]], [[0], [1, 2, 6], [4, 7], [3, 5]], [[0, 1, 2, 6], [4, 7], [3, 5]]] :=
  of_decide_eq_true checkedBatch275.2.2.2.2

end MarkedDeterminantCoverage2
