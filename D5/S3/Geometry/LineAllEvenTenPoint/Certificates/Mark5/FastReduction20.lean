/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction20
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction20.checked400
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out400 : List Schedule := []

def out401 : List Schedule := [[[[0], [2], [1, 6], [5], [4], [3, 7]], [[0, 2, 6], [1, 5], [4], [7], [3]], [[6], [2], [0, 5], [1, 4, 7], [3]], [[6], [2], [5], [0, 7], [4], [1, 3]], [[6], [2, 5, 7], [0], [4], [3], [1]], [[6, 7], [5], [2], [0, 4], [3], [1]], [[7], [6], [5], [2, 4], [0, 3], [1]], [[7], [6], [5], [4], [2, 3], [0, 1]]]]

def out402 : List Schedule := []

def out403 : List Schedule := []

def out404 : List Schedule := []

private theorem checkedBatch400 :
    (decide (fastSearch 5 13 [1, 0, 2, 6, 5, 4, 3, 7] = out400) = true) ∧
    (decide (fastSearch 5 13 [0, 2, 1, 6, 5, 4, 3, 7] = out401) = true) ∧
    (decide (fastSearch 5 13 [2, 1, 0, 6, 5, 4, 3, 7] = out402) = true) ∧
    (decide (fastSearch 5 13 [0, 1, 6, 5, 4, 3, 2, 7] = out403) = true) ∧
    (decide (fastSearch 5 13 [1, 0, 6, 5, 4, 3, 2, 7] = out404) = true) := by decide +kernel

theorem checked400 : fastSearch 5 13 [1, 0, 2, 6, 5, 4, 3, 7] = out400 :=
  of_decide_eq_true checkedBatch400.1

theorem checked401 : fastSearch 5 13 [0, 2, 1, 6, 5, 4, 3, 7] = out401 :=
  of_decide_eq_true checkedBatch400.2.1

theorem checked402 : fastSearch 5 13 [2, 1, 0, 6, 5, 4, 3, 7] = out402 :=
  of_decide_eq_true checkedBatch400.2.2.1

theorem checked403 : fastSearch 5 13 [0, 1, 6, 5, 4, 3, 2, 7] = out403 :=
  of_decide_eq_true checkedBatch400.2.2.2.1

theorem checked404 : fastSearch 5 13 [1, 0, 6, 5, 4, 3, 2, 7] = out404 :=
  of_decide_eq_true checkedBatch400.2.2.2.2

def out405 : List Schedule := []

def out406 : List Schedule := []

def out407 : List Schedule := []

def out408 : List Schedule := []

def out409 : List Schedule := []

private theorem checkedBatch405 :
    (decide (fastSearch 5 13 [0, 6, 5, 4, 3, 2, 1, 7] = out405) = true) ∧
    (decide (fastSearch 5 13 [6, 5, 4, 3, 2, 1, 0, 7] = out406) = true) ∧
    (decide (fastSearch 5 12 [1, 3, 2, 0, 4, 5, 7, 6] = out407) = true) ∧
    (decide (fastSearch 5 12 [1, 3, 2, 0, 5, 4, 7, 6] = out408) = true) ∧
    (decide (fastSearch 5 12 [1, 5, 4, 3, 2, 0, 7, 6] = out409) = true) := by decide +kernel

theorem checked405 : fastSearch 5 13 [0, 6, 5, 4, 3, 2, 1, 7] = out405 :=
  of_decide_eq_true checkedBatch405.1

theorem checked406 : fastSearch 5 13 [6, 5, 4, 3, 2, 1, 0, 7] = out406 :=
  of_decide_eq_true checkedBatch405.2.1

theorem checked407 : fastSearch 5 12 [1, 3, 2, 0, 4, 5, 7, 6] = out407 :=
  of_decide_eq_true checkedBatch405.2.2.1

theorem checked408 : fastSearch 5 12 [1, 3, 2, 0, 5, 4, 7, 6] = out408 :=
  of_decide_eq_true checkedBatch405.2.2.2.1

theorem checked409 : fastSearch 5 12 [1, 5, 4, 3, 2, 0, 7, 6] = out409 :=
  of_decide_eq_true checkedBatch405.2.2.2.2

def out410 : List Schedule := []

def out411 : List Schedule := []

def out412 : List Schedule := []

def out413 : List Schedule := []

private theorem checkedBatch410 :
    (decide (fastSearch 5 11 [3, 1, 2, 4, 0, 7, 5, 6] = out410) = true) ∧
    (decide (fastSearch 5 11 [3, 1, 2, 0, 7, 4, 5, 6] = out411) = true) ∧
    (decide (fastSearch 5 11 [1, 3, 2, 7, 4, 0, 5, 6] = out412) = true) ∧
    (decide (fastSearch 5 11 [1, 3, 2, 7, 4, 0, 6, 5] = out413) = true) ∧
    (decide (fastNext 5 [1, 3, 2, 0, 4, 7, 5, 6] = [[[1, 3], [2], [0, 4], [7], [5], [6]],
      [[1, 3], [2], [0], [4, 7], [5], [6]],
      [[1], [3], [2], [0, 4, 7], [5], [6]],
      [[1], [3], [2], [0, 4, 7], [5, 6]]]) = true) := by decide +kernel

theorem checked410 : fastSearch 5 11 [3, 1, 2, 4, 0, 7, 5, 6] = out410 :=
  of_decide_eq_true checkedBatch410.1

theorem checked411 : fastSearch 5 11 [3, 1, 2, 0, 7, 4, 5, 6] = out411 :=
  of_decide_eq_true checkedBatch410.2.1

theorem checked412 : fastSearch 5 11 [1, 3, 2, 7, 4, 0, 5, 6] = out412 :=
  of_decide_eq_true checkedBatch410.2.2.1

theorem checked413 : fastSearch 5 11 [1, 3, 2, 7, 4, 0, 6, 5] = out413 :=
  of_decide_eq_true checkedBatch410.2.2.2.1

theorem next414 : fastNext 5 [1, 3, 2, 0, 4, 7, 5, 6] = [[[1, 3], [2], [0, 4], [7], [5], [6]], [[1, 3], [2], [0], [4, 7], [5], [6]], [[1], [3], [2], [0, 4, 7], [5], [6]], [[1], [3], [2], [0, 4, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch410.2.2.2.2

def out415 : List Schedule := []

def out416 : List Schedule := []

def out417 : List Schedule := []

def out418 : List Schedule := []

def out419 : List Schedule := []

private theorem checkedBatch415 :
    (decide (fastSearch 5 12 [1, 0, 4, 3, 2, 7, 5, 6] = out415) = true) ∧
    (decide (fastSearch 5 12 [1, 4, 3, 2, 0, 7, 5, 6] = out416) = true) ∧
    (decide (fastSearch 5 11 [1, 3, 2, 0, 7, 5, 4, 6] = out417) = true) ∧
    (decide (fastSearch 5 11 [1, 2, 0, 7, 3, 5, 4, 6] = out418) = true) ∧
    (decide (fastSearch 5 11 [1, 0, 7, 3, 2, 5, 4, 6] = out419) = true) := by decide +kernel

theorem checked415 : fastSearch 5 12 [1, 0, 4, 3, 2, 7, 5, 6] = out415 :=
  of_decide_eq_true checkedBatch415.1

theorem checked416 : fastSearch 5 12 [1, 4, 3, 2, 0, 7, 5, 6] = out416 :=
  of_decide_eq_true checkedBatch415.2.1

theorem checked417 : fastSearch 5 11 [1, 3, 2, 0, 7, 5, 4, 6] = out417 :=
  of_decide_eq_true checkedBatch415.2.2.1

theorem checked418 : fastSearch 5 11 [1, 2, 0, 7, 3, 5, 4, 6] = out418 :=
  of_decide_eq_true checkedBatch415.2.2.2.1

theorem checked419 : fastSearch 5 11 [1, 0, 7, 3, 2, 5, 4, 6] = out419 :=
  of_decide_eq_true checkedBatch415.2.2.2.2

end MarkedDeterminantCoverage5
