/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction20
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction20.checked400
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out400 : List Schedule := []

def out401 : List Schedule := [[[[3], [1], [0, 6], [2], [5], [4, 7]], [[3], [1], [6], [0, 2, 5], [7], [4]], [[3], [1, 6], [5], [2], [0, 7], [4]], [[3], [6], [1, 5], [2], [7], [0, 4]], [[3], [6], [5], [1, 2, 7], [4], [0]], [[3, 6], [5], [7], [2], [1, 4], [0]], [[6], [3, 5, 7], [2, 4], [1], [0]], [[6, 7], [5], [3, 4], [2], [1], [0]]], [[[3], [1], [0, 6], [2], [5], [4, 7]], [[3], [1, 6], [0, 2, 5, 7], [4]], [[3, 6], [1, 7], [5], [2], [0], [4]], [[6], [3, 7], [1, 5], [2], [0], [4]], [[6], [7], [3, 5], [1], [2], [0, 4]], [[6], [7], [5], [3], [1, 2, 4], [0]], [[6, 7], [5], [3, 4], [2], [1], [0]]]]

def out402 : List Schedule := []

def out403 : List Schedule := [[[[0, 3], [6], [2], [1, 5], [7], [4]], [[3], [0, 6], [2], [5], [1, 7], [4]], [[3], [6], [0, 2, 5], [7], [1], [4]], [[3, 6], [5], [2], [0, 7], [1], [4]], [[6], [3], [5], [2, 7], [0, 1, 4]], [[6], [3, 5, 7], [2, 4], [1], [0]], [[6, 7], [5], [3, 4], [2], [1], [0]]]]

def out404 : List Schedule := []

private theorem checkedBatch400 :
    (decide (fastSearch 2 12 [3, 1, 0, 2, 6, 5, 4, 7] = out400) = true) ∧
    (decide (fastSearch 2 12 [3, 1, 0, 6, 2, 5, 4, 7] = out401) = true) ∧
    (decide (fastSearch 2 12 [1, 0, 3, 2, 6, 5, 7, 4] = out402) = true) ∧
    (decide (fastSearch 2 11 [0, 3, 6, 2, 1, 5, 7, 4] = out403) = true) ∧
    (decide (fastSearch 2 11 [3, 0, 1, 2, 6, 7, 5, 4] = out404) = true) := by decide +kernel

theorem checked400 : fastSearch 2 12 [3, 1, 0, 2, 6, 5, 4, 7] = out400 :=
  of_decide_eq_true checkedBatch400.1

theorem checked401 : fastSearch 2 12 [3, 1, 0, 6, 2, 5, 4, 7] = out401 :=
  of_decide_eq_true checkedBatch400.2.1

theorem checked402 : fastSearch 2 12 [1, 0, 3, 2, 6, 5, 7, 4] = out402 :=
  of_decide_eq_true checkedBatch400.2.2.1

theorem checked403 : fastSearch 2 11 [0, 3, 6, 2, 1, 5, 7, 4] = out403 :=
  of_decide_eq_true checkedBatch400.2.2.2.1

theorem checked404 : fastSearch 2 11 [3, 0, 1, 2, 6, 7, 5, 4] = out404 :=
  of_decide_eq_true checkedBatch400.2.2.2.2

def out405 : List Schedule := []

def out408 : List Schedule := []

def out409 : List Schedule := []

private theorem checkedBatch405 :
    (decide (fastSearch 2 11 [3, 0, 6, 2, 1, 7, 5, 4] = out405) = true) ∧
    (decide (fastNext 2 [0, 3, 1, 2, 6, 5, 7, 4] = [[[0], [3], [1, 2, 6], [5], [7], [4]],
      [[0, 3], [1], [2], [6], [5, 7], [4]],
      [[0, 3], [1, 2, 6], [5, 7], [4]]]) = true) ∧
    (decide (fastNext 2 [0, 1, 3, 2, 6, 5, 4, 7] = [[[0, 1, 3], [2], [6], [5], [4], [7]],
      [[0, 1, 3], [2, 6], [5], [4], [7]],
      [[0, 1], [3], [2], [6], [5], [4, 7]],
      [[0], [1, 3], [2], [6], [5], [4, 7]]]) = true) ∧
    (decide (fastSearch 2 13 [0, 3, 2, 1, 6, 5, 4, 7] = out408) = true) ∧
    (decide (fastSearch 2 13 [3, 2, 1, 0, 6, 5, 4, 7] = out409) = true) := by decide +kernel

theorem checked405 : fastSearch 2 11 [3, 0, 6, 2, 1, 7, 5, 4] = out405 :=
  of_decide_eq_true checkedBatch405.1

theorem next406 : fastNext 2 [0, 3, 1, 2, 6, 5, 7, 4] = [[[0], [3], [1, 2, 6], [5], [7], [4]], [[0, 3], [1], [2], [6], [5, 7], [4]], [[0, 3], [1, 2, 6], [5, 7], [4]]] :=
  of_decide_eq_true checkedBatch405.2.1

theorem next407 : fastNext 2 [0, 1, 3, 2, 6, 5, 4, 7] = [[[0, 1, 3], [2], [6], [5], [4], [7]], [[0, 1, 3], [2, 6], [5], [4], [7]], [[0, 1], [3], [2], [6], [5], [4, 7]], [[0], [1, 3], [2], [6], [5], [4, 7]]] :=
  of_decide_eq_true checkedBatch405.2.2.1

theorem checked408 : fastSearch 2 13 [0, 3, 2, 1, 6, 5, 4, 7] = out408 :=
  of_decide_eq_true checkedBatch405.2.2.2.1

theorem checked409 : fastSearch 2 13 [3, 2, 1, 0, 6, 5, 4, 7] = out409 :=
  of_decide_eq_true checkedBatch405.2.2.2.2

def out410 : List Schedule := []

def out411 : List Schedule := []

def out412 : List Schedule := []

def out413 : List Schedule := []

def out414 : List Schedule := []

private theorem checkedBatch410 :
    (decide (fastSearch 2 13 [0, 2, 1, 6, 5, 4, 3, 7] = out410) = true) ∧
    (decide (fastSearch 2 13 [2, 1, 0, 6, 5, 4, 3, 7] = out411) = true) ∧
    (decide (fastSearch 2 13 [0, 1, 6, 5, 4, 3, 2, 7] = out412) = true) ∧
    (decide (fastSearch 2 13 [1, 0, 6, 5, 4, 3, 2, 7] = out413) = true) ∧
    (decide (fastSearch 2 13 [0, 6, 5, 4, 3, 2, 1, 7] = out414) = true) := by decide +kernel

theorem checked410 : fastSearch 2 13 [0, 2, 1, 6, 5, 4, 3, 7] = out410 :=
  of_decide_eq_true checkedBatch410.1

theorem checked411 : fastSearch 2 13 [2, 1, 0, 6, 5, 4, 3, 7] = out411 :=
  of_decide_eq_true checkedBatch410.2.1

theorem checked412 : fastSearch 2 13 [0, 1, 6, 5, 4, 3, 2, 7] = out412 :=
  of_decide_eq_true checkedBatch410.2.2.1

theorem checked413 : fastSearch 2 13 [1, 0, 6, 5, 4, 3, 2, 7] = out413 :=
  of_decide_eq_true checkedBatch410.2.2.2.1

theorem checked414 : fastSearch 2 13 [0, 6, 5, 4, 3, 2, 1, 7] = out414 :=
  of_decide_eq_true checkedBatch410.2.2.2.2

def out415 : List Schedule := []

def out416 : List Schedule := []

def out417 : List Schedule := []

def out418 : List Schedule := []

def out419 : List Schedule := []

private theorem checkedBatch415 :
    (decide (fastSearch 2 13 [6, 5, 4, 3, 2, 1, 0, 7] = out415) = true) ∧
    (decide (fastSearch 2 11 [3, 1, 2, 4, 0, 5, 7, 6] = out416) = true) ∧
    (decide (fastSearch 2 11 [1, 3, 2, 5, 4, 0, 7, 6] = out417) = true) ∧
    (decide (fastSearch 2 11 [3, 1, 2, 0, 4, 7, 5, 6] = out418) = true) ∧
    (decide (fastSearch 2 11 [1, 3, 2, 4, 0, 7, 5, 6] = out419) = true) := by decide +kernel

theorem checked415 : fastSearch 2 13 [6, 5, 4, 3, 2, 1, 0, 7] = out415 :=
  of_decide_eq_true checkedBatch415.1

theorem checked416 : fastSearch 2 11 [3, 1, 2, 4, 0, 5, 7, 6] = out416 :=
  of_decide_eq_true checkedBatch415.2.1

theorem checked417 : fastSearch 2 11 [1, 3, 2, 5, 4, 0, 7, 6] = out417 :=
  of_decide_eq_true checkedBatch415.2.2.1

theorem checked418 : fastSearch 2 11 [3, 1, 2, 0, 4, 7, 5, 6] = out418 :=
  of_decide_eq_true checkedBatch415.2.2.2.1

theorem checked419 : fastSearch 2 11 [1, 3, 2, 4, 0, 7, 5, 6] = out419 :=
  of_decide_eq_true checkedBatch415.2.2.2.2

end MarkedDeterminantCoverage2
