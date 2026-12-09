/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction13
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction13.checked260
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out260 : List Schedule := []

def out261 : List Schedule := []

def out262 : List Schedule := []

def out263 : List Schedule := []

private theorem checkedBatch260 :
    (decide (fastSearch 7 10 [4, 3, 0, 2, 6, 7, 5, 1] = out260) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 4, 6, 2, 7, 5, 1] = out261) = true) ∧
    (decide (fastSearch 7 10 [0, 4, 3, 6, 2, 7, 5, 1] = out262) = true) ∧
    (decide (fastSearch 7 10 [4, 3, 0, 6, 2, 7, 5, 1] = out263) = true) ∧
    (decide (fastNext 7 [0, 3, 4, 2, 6, 1, 5, 7] = [[[0, 3, 4], [2], [6], [1], [5], [7]],
      [[0, 3], [4], [2, 6], [1], [5], [7]],
      [[0], [3, 4], [2, 6], [1], [5], [7]],
      [[0, 3], [4], [2], [6], [1, 5], [7]],
      [[0], [3, 4], [2], [6], [1, 5], [7]],
      [[0], [3], [4], [2, 6], [1, 5], [7]],
      [[0, 3, 4], [2, 6], [1, 5], [7]],
      [[0, 3, 4], [2], [6], [1], [5, 7]],
      [[0, 3, 4], [2], [6], [1, 5, 7]],
      [[0, 3], [4], [2, 6], [1, 5, 7]],
      [[0], [3, 4], [2, 6], [1, 5, 7]],
      [[0, 3, 4], [2, 6], [1, 5, 7]]]) = true) := by decide +kernel

theorem checked260 : fastSearch 7 10 [4, 3, 0, 2, 6, 7, 5, 1] = out260 :=
  of_decide_eq_true checkedBatch260.1

theorem checked261 : fastSearch 7 10 [3, 0, 4, 6, 2, 7, 5, 1] = out261 :=
  of_decide_eq_true checkedBatch260.2.1

theorem checked262 : fastSearch 7 10 [0, 4, 3, 6, 2, 7, 5, 1] = out262 :=
  of_decide_eq_true checkedBatch260.2.2.1

theorem checked263 : fastSearch 7 10 [4, 3, 0, 6, 2, 7, 5, 1] = out263 :=
  of_decide_eq_true checkedBatch260.2.2.2.1

theorem next264 : fastNext 7 [0, 3, 4, 2, 6, 1, 5, 7] = [[[0, 3, 4], [2], [6], [1], [5], [7]], [[0, 3], [4], [2, 6], [1], [5], [7]], [[0], [3, 4], [2, 6], [1], [5], [7]], [[0, 3], [4], [2], [6], [1, 5], [7]], [[0], [3, 4], [2], [6], [1, 5], [7]], [[0], [3], [4], [2, 6], [1, 5], [7]], [[0, 3, 4], [2, 6], [1, 5], [7]], [[0, 3, 4], [2], [6], [1], [5, 7]], [[0, 3, 4], [2], [6], [1, 5, 7]], [[0, 3], [4], [2, 6], [1, 5, 7]], [[0], [3, 4], [2, 6], [1, 5, 7]], [[0, 3, 4], [2, 6], [1, 5, 7]]] :=
  of_decide_eq_true checkedBatch260.2.2.2.2

def out265 : List Schedule := []

def out267 : List Schedule := []

def out268 : List Schedule := []

def out269 : List Schedule := []

private theorem checkedBatch265 :
    (decide (fastSearch 7 11 [3, 0, 4, 2, 6, 1, 7, 5] = out265) = true) ∧
    (decide (fastNext 7 [0, 3, 2, 4, 1, 6, 5, 7] = [[[0, 3], [2, 4], [1], [6], [5], [7]],
      [[0, 3], [2], [4], [1, 6], [5], [7]],
      [[0], [3], [2, 4], [1, 6], [5], [7]],
      [[0, 3], [2, 4], [1, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 12 [0, 3, 2, 1, 6, 5, 4, 7] = out267) = true) ∧
    (decide (fastSearch 7 12 [0, 3, 2, 5, 4, 1, 7, 6] = out268) = true) ∧
    (decide (fastSearch 7 12 [3, 0, 2, 4, 1, 7, 6, 5] = out269) = true) := by decide +kernel

theorem checked265 : fastSearch 7 11 [3, 0, 4, 2, 6, 1, 7, 5] = out265 :=
  of_decide_eq_true checkedBatch265.1

theorem next266 : fastNext 7 [0, 3, 2, 4, 1, 6, 5, 7] = [[[0, 3], [2, 4], [1], [6], [5], [7]], [[0, 3], [2], [4], [1, 6], [5], [7]], [[0], [3], [2, 4], [1, 6], [5], [7]], [[0, 3], [2, 4], [1, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch265.2.1

theorem checked267 : fastSearch 7 12 [0, 3, 2, 1, 6, 5, 4, 7] = out267 :=
  of_decide_eq_true checkedBatch265.2.2.1

theorem checked268 : fastSearch 7 12 [0, 3, 2, 5, 4, 1, 7, 6] = out268 :=
  of_decide_eq_true checkedBatch265.2.2.2.1

theorem checked269 : fastSearch 7 12 [3, 0, 2, 4, 1, 7, 6, 5] = out269 :=
  of_decide_eq_true checkedBatch265.2.2.2.2

def out270 : List Schedule := []

def out271 : List Schedule := []

def out272 : List Schedule := []

def out274 : List Schedule := []

private theorem checkedBatch270 :
    (decide (fastSearch 7 12 [3, 0, 2, 1, 7, 6, 5, 4] = out270) = true) ∧
    (decide (fastSearch 7 12 [0, 3, 2, 7, 6, 5, 4, 1] = out271) = true) ∧
    (decide (fastSearch 7 12 [3, 0, 2, 7, 6, 5, 4, 1] = out272) = true) ∧
    (decide (fastNext 7 [0, 3, 2, 1, 4, 5, 6, 7] = [[[0, 3], [2], [1, 4], [5], [6], [7]],
      [[0, 3], [2], [1], [4, 5], [6], [7]],
      [[0], [3], [2], [1, 4, 5], [6], [7]],
      [[0, 3], [2], [1], [4], [5, 6], [7]],
      [[0], [3], [2], [1, 4], [5, 6], [7]],
      [[0], [3], [2], [1], [4, 5, 6], [7]],
      [[0], [3], [2], [1, 4, 5], [6, 7]],
      [[0, 3], [2], [1, 4], [5, 6, 7]],
      [[0, 3], [2], [1], [4, 5, 6, 7]],
      [[0], [3], [2], [1, 4, 5, 6, 7]],
      [[0, 3], [2], [1, 4, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [4, 1, 2, 3, 0, 5, 6, 7] = out274) = true) := by decide +kernel

theorem checked270 : fastSearch 7 12 [3, 0, 2, 1, 7, 6, 5, 4] = out270 :=
  of_decide_eq_true checkedBatch270.1

theorem checked271 : fastSearch 7 12 [0, 3, 2, 7, 6, 5, 4, 1] = out271 :=
  of_decide_eq_true checkedBatch270.2.1

theorem checked272 : fastSearch 7 12 [3, 0, 2, 7, 6, 5, 4, 1] = out272 :=
  of_decide_eq_true checkedBatch270.2.2.1

theorem next273 : fastNext 7 [0, 3, 2, 1, 4, 5, 6, 7] = [[[0, 3], [2], [1, 4], [5], [6], [7]], [[0, 3], [2], [1], [4, 5], [6], [7]], [[0], [3], [2], [1, 4, 5], [6], [7]], [[0, 3], [2], [1], [4], [5, 6], [7]], [[0], [3], [2], [1, 4], [5, 6], [7]], [[0], [3], [2], [1], [4, 5, 6], [7]], [[0], [3], [2], [1, 4, 5], [6, 7]], [[0, 3], [2], [1, 4], [5, 6, 7]], [[0, 3], [2], [1], [4, 5, 6, 7]], [[0], [3], [2], [1, 4, 5, 6, 7]], [[0, 3], [2], [1, 4, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch270.2.2.2.1

theorem checked274 : fastSearch 7 11 [4, 1, 2, 3, 0, 5, 6, 7] = out274 :=
  of_decide_eq_true checkedBatch270.2.2.2.2

def out275 : List Schedule := []

def out276 : List Schedule := []

def out277 : List Schedule := []

def out278 : List Schedule := []

def out279 : List Schedule := []

private theorem checkedBatch275 :
    (decide (fastSearch 7 11 [4, 1, 2, 0, 5, 3, 6, 7] = out275) = true) ∧
    (decide (fastSearch 7 11 [1, 4, 2, 5, 3, 0, 6, 7] = out276) = true) ∧
    (decide (fastSearch 7 11 [4, 1, 2, 0, 3, 6, 5, 7] = out277) = true) ∧
    (decide (fastSearch 7 11 [1, 4, 2, 3, 0, 6, 5, 7] = out278) = true) ∧
    (decide (fastSearch 7 11 [1, 4, 2, 0, 6, 5, 3, 7] = out279) = true) := by decide +kernel

theorem checked275 : fastSearch 7 11 [4, 1, 2, 0, 5, 3, 6, 7] = out275 :=
  of_decide_eq_true checkedBatch275.1

theorem checked276 : fastSearch 7 11 [1, 4, 2, 5, 3, 0, 6, 7] = out276 :=
  of_decide_eq_true checkedBatch275.2.1

theorem checked277 : fastSearch 7 11 [4, 1, 2, 0, 3, 6, 5, 7] = out277 :=
  of_decide_eq_true checkedBatch275.2.2.1

theorem checked278 : fastSearch 7 11 [1, 4, 2, 3, 0, 6, 5, 7] = out278 :=
  of_decide_eq_true checkedBatch275.2.2.2.1

theorem checked279 : fastSearch 7 11 [1, 4, 2, 0, 6, 5, 3, 7] = out279 :=
  of_decide_eq_true checkedBatch275.2.2.2.2

end MarkedDeterminantCoverage7
