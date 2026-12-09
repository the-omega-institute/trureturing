/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction13
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction13.checked260
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out260 : List Schedule := []

def out262 : List Schedule := []

def out263 : List Schedule := []

def out264 : List Schedule := []

private theorem checkedBatch260 :
    (decide (fastSearch 6 10 [4, 2, 5, 0, 7, 3, 1, 6] = out260) = true) ∧
    (decide (fastNext 6 [2, 4, 0, 5, 1, 3, 7, 6] = [[[2, 4], [0, 5], [1], [3], [7], [6]],
      [[2, 4], [0], [5], [1, 3], [7], [6]],
      [[2], [4], [0, 5], [1, 3], [7], [6]],
      [[2, 4], [0], [5], [1], [3, 7], [6]],
      [[2], [4], [0, 5], [1], [3, 7], [6]],
      [[2], [4], [0], [5], [1, 3, 7], [6]],
      [[2, 4], [0, 5], [1, 3, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 10 [4, 2, 1, 0, 5, 7, 3, 6] = out262) = true) ∧
    (decide (fastSearch 6 10 [2, 4, 5, 1, 0, 7, 3, 6] = out263) = true) ∧
    (decide (fastSearch 6 10 [4, 2, 0, 1, 7, 5, 3, 6] = out264) = true) := by decide +kernel

theorem checked260 : fastSearch 6 10 [4, 2, 5, 0, 7, 3, 1, 6] = out260 :=
  of_decide_eq_true checkedBatch260.1

theorem next261 : fastNext 6 [2, 4, 0, 5, 1, 3, 7, 6] = [[[2, 4], [0, 5], [1], [3], [7], [6]], [[2, 4], [0], [5], [1, 3], [7], [6]], [[2], [4], [0, 5], [1, 3], [7], [6]], [[2, 4], [0], [5], [1], [3, 7], [6]], [[2], [4], [0, 5], [1], [3, 7], [6]], [[2], [4], [0], [5], [1, 3, 7], [6]], [[2, 4], [0, 5], [1, 3, 7], [6]]] :=
  of_decide_eq_true checkedBatch260.2.1

theorem checked262 : fastSearch 6 10 [4, 2, 1, 0, 5, 7, 3, 6] = out262 :=
  of_decide_eq_true checkedBatch260.2.2.1

theorem checked263 : fastSearch 6 10 [2, 4, 5, 1, 0, 7, 3, 6] = out263 :=
  of_decide_eq_true checkedBatch260.2.2.2.1

theorem checked264 : fastSearch 6 10 [4, 2, 0, 1, 7, 5, 3, 6] = out264 :=
  of_decide_eq_true checkedBatch260.2.2.2.2

def out265 : List Schedule := []

def out266 : List Schedule := []

def out267 : List Schedule := []

def out268 : List Schedule := []

def out269 : List Schedule := []

private theorem checkedBatch265 :
    (decide (fastSearch 6 10 [2, 4, 1, 0, 7, 5, 3, 6] = out265) = true) ∧
    (decide (fastSearch 6 10 [2, 4, 0, 7, 5, 1, 3, 6] = out266) = true) ∧
    (decide (fastSearch 6 10 [4, 2, 1, 0, 7, 5, 6, 3] = out267) = true) ∧
    (decide (fastSearch 6 10 [2, 4, 0, 7, 5, 1, 6, 3] = out268) = true) ∧
    (decide (fastSearch 6 10 [2, 4, 7, 5, 1, 0, 6, 3] = out269) = true) := by decide +kernel

theorem checked265 : fastSearch 6 10 [2, 4, 1, 0, 7, 5, 3, 6] = out265 :=
  of_decide_eq_true checkedBatch265.1

theorem checked266 : fastSearch 6 10 [2, 4, 0, 7, 5, 1, 3, 6] = out266 :=
  of_decide_eq_true checkedBatch265.2.1

theorem checked267 : fastSearch 6 10 [4, 2, 1, 0, 7, 5, 6, 3] = out267 :=
  of_decide_eq_true checkedBatch265.2.2.1

theorem checked268 : fastSearch 6 10 [2, 4, 0, 7, 5, 1, 6, 3] = out268 :=
  of_decide_eq_true checkedBatch265.2.2.2.1

theorem checked269 : fastSearch 6 10 [2, 4, 7, 5, 1, 0, 6, 3] = out269 :=
  of_decide_eq_true checkedBatch265.2.2.2.2

def out270 : List Schedule := []

def out272 : List Schedule := []

def out273 : List Schedule := []

def out274 : List Schedule := []

private theorem checkedBatch270 :
    (decide (fastSearch 6 10 [4, 2, 7, 5, 1, 0, 6, 3] = out270) = true) ∧
    (decide (fastNext 6 [2, 4, 0, 1, 5, 7, 3, 6] = [[[2, 4], [0, 1], [5], [7], [3], [6]],
      [[2, 4], [0], [1, 5], [7], [3], [6]],
      [[2], [4], [0, 1, 5], [7], [3], [6]],
      [[2, 4], [0], [1], [5, 7], [3], [6]],
      [[2], [4], [0, 1], [5, 7], [3], [6]],
      [[2], [4], [0], [1, 5, 7], [3], [6]],
      [[2], [4], [0, 1, 5], [7], [3, 6]],
      [[2, 4], [0, 1], [5, 7], [3, 6]],
      [[2], [4], [0], [1, 5, 7], [3, 6]],
      [[2], [4], [0, 1, 5, 7], [3, 6]],
      [[2, 4], [0, 1, 5, 7], [3, 6]]]) = true) ∧
    (decide (fastSearch 6 10 [2, 5, 4, 0, 1, 7, 3, 6] = out272) = true) ∧
    (decide (fastSearch 6 9 [4, 2, 0, 7, 5, 1, 3, 6] = out273) = true) ∧
    (decide (fastSearch 6 9 [2, 4, 7, 5, 0, 1, 3, 6] = out274) = true) := by decide +kernel

theorem checked270 : fastSearch 6 10 [4, 2, 7, 5, 1, 0, 6, 3] = out270 :=
  of_decide_eq_true checkedBatch270.1

theorem next271 : fastNext 6 [2, 4, 0, 1, 5, 7, 3, 6] = [[[2, 4], [0, 1], [5], [7], [3], [6]], [[2, 4], [0], [1, 5], [7], [3], [6]], [[2], [4], [0, 1, 5], [7], [3], [6]], [[2, 4], [0], [1], [5, 7], [3], [6]], [[2], [4], [0, 1], [5, 7], [3], [6]], [[2], [4], [0], [1, 5, 7], [3], [6]], [[2], [4], [0, 1, 5], [7], [3, 6]], [[2, 4], [0, 1], [5, 7], [3, 6]], [[2], [4], [0], [1, 5, 7], [3, 6]], [[2], [4], [0, 1, 5, 7], [3, 6]], [[2, 4], [0, 1, 5, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch270.2.1

theorem checked272 : fastSearch 6 10 [2, 5, 4, 0, 1, 7, 3, 6] = out272 :=
  of_decide_eq_true checkedBatch270.2.2.1

theorem checked273 : fastSearch 6 9 [4, 2, 0, 7, 5, 1, 3, 6] = out273 :=
  of_decide_eq_true checkedBatch270.2.2.2.1

theorem checked274 : fastSearch 6 9 [2, 4, 7, 5, 0, 1, 3, 6] = out274 :=
  of_decide_eq_true checkedBatch270.2.2.2.2

def out275 : List Schedule := []

def out276 : List Schedule := []

def out277 : List Schedule := []

def out278 : List Schedule := []

def out279 : List Schedule := []

private theorem checkedBatch275 :
    (decide (fastSearch 6 9 [4, 2, 0, 5, 7, 3, 1, 6] = out275) = true) ∧
    (decide (fastSearch 6 9 [2, 4, 5, 0, 7, 3, 1, 6] = out276) = true) ∧
    (decide (fastSearch 6 9 [2, 4, 0, 7, 5, 3, 1, 6] = out277) = true) ∧
    (decide (fastSearch 6 9 [4, 2, 7, 5, 0, 3, 1, 6] = out278) = true) ∧
    (decide (fastSearch 6 9 [2, 4, 7, 5, 0, 1, 6, 3] = out279) = true) := by decide +kernel

theorem checked275 : fastSearch 6 9 [4, 2, 0, 5, 7, 3, 1, 6] = out275 :=
  of_decide_eq_true checkedBatch275.1

theorem checked276 : fastSearch 6 9 [2, 4, 5, 0, 7, 3, 1, 6] = out276 :=
  of_decide_eq_true checkedBatch275.2.1

theorem checked277 : fastSearch 6 9 [2, 4, 0, 7, 5, 3, 1, 6] = out277 :=
  of_decide_eq_true checkedBatch275.2.2.1

theorem checked278 : fastSearch 6 9 [4, 2, 7, 5, 0, 3, 1, 6] = out278 :=
  of_decide_eq_true checkedBatch275.2.2.2.1

theorem checked279 : fastSearch 6 9 [2, 4, 7, 5, 0, 1, 6, 3] = out279 :=
  of_decide_eq_true checkedBatch275.2.2.2.2

end MarkedDeterminantCoverage6
