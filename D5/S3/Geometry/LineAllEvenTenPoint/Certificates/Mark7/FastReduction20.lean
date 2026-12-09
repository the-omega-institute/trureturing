/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction20
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction20.checked400
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out400 : List Schedule := []

def out402 : List Schedule := []

def out404 : List Schedule := []

private theorem checkedBatch400 :
    (decide (fastSearch 7 10 [1, 5, 4, 0, 2, 6, 7, 3] = out400) = true) ∧
    (decide (fastNext 7 [1, 0, 4, 5, 2, 6, 3, 7] = [[[1], [0, 4, 5], [2], [6], [3], [7]],
      [[1], [0, 4], [5], [2, 6], [3], [7]],
      [[1], [0], [4, 5], [2, 6], [3], [7]],
      [[1], [0, 4, 5], [2], [6], [3, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [1, 4, 0, 5, 2, 7, 6, 3] = out402) = true) ∧
    (decide (fastNext 7 [1, 0, 4, 2, 5, 3, 6, 7] = [[[1], [0, 4], [2, 5], [3], [6], [7]],
      [[1], [0, 4], [2], [5], [3, 6], [7]],
      [[1], [0], [4], [2, 5], [3, 6], [7]],
      [[1], [0, 4], [2, 5], [3, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [2, 4, 1, 3, 0, 6, 5, 7] = out404) = true) := by decide +kernel

theorem checked400 : fastSearch 7 10 [1, 5, 4, 0, 2, 6, 7, 3] = out400 :=
  of_decide_eq_true checkedBatch400.1

theorem next401 : fastNext 7 [1, 0, 4, 5, 2, 6, 3, 7] = [[[1], [0, 4, 5], [2], [6], [3], [7]], [[1], [0, 4], [5], [2, 6], [3], [7]], [[1], [0], [4, 5], [2, 6], [3], [7]], [[1], [0, 4, 5], [2], [6], [3, 7]]] :=
  of_decide_eq_true checkedBatch400.2.1

theorem checked402 : fastSearch 7 11 [1, 4, 0, 5, 2, 7, 6, 3] = out402 :=
  of_decide_eq_true checkedBatch400.2.2.1

theorem next403 : fastNext 7 [1, 0, 4, 2, 5, 3, 6, 7] = [[[1], [0, 4], [2, 5], [3], [6], [7]], [[1], [0, 4], [2], [5], [3, 6], [7]], [[1], [0], [4], [2, 5], [3, 6], [7]], [[1], [0, 4], [2, 5], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch400.2.2.2.1

theorem checked404 : fastSearch 7 10 [2, 4, 1, 3, 0, 6, 5, 7] = out404 :=
  of_decide_eq_true checkedBatch400.2.2.2.2

def out405 : List Schedule := []

def out406 : List Schedule := []

def out407 : List Schedule := []

def out409 : List Schedule := []

private theorem checkedBatch405 :
    (decide (fastSearch 7 10 [2, 4, 1, 0, 6, 3, 5, 7] = out405) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 4, 6, 3, 0, 5, 7] = out406) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 4, 6, 3, 0, 7, 5] = out407) = true) ∧
    (decide (fastNext 7 [2, 1, 4, 0, 3, 6, 5, 7] = [[[2], [1, 4], [0, 3], [6], [5], [7]],
      [[2], [1, 4], [0], [3, 6], [5], [7]],
      [[2], [1], [4], [0, 3, 6], [5], [7]],
      [[2], [1], [4], [0, 3, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 1, 0, 4, 6, 3, 5, 7] = out409) = true) := by decide +kernel

theorem checked405 : fastSearch 7 10 [2, 4, 1, 0, 6, 3, 5, 7] = out405 :=
  of_decide_eq_true checkedBatch405.1

theorem checked406 : fastSearch 7 10 [2, 1, 4, 6, 3, 0, 5, 7] = out406 :=
  of_decide_eq_true checkedBatch405.2.1

theorem checked407 : fastSearch 7 10 [2, 1, 4, 6, 3, 0, 7, 5] = out407 :=
  of_decide_eq_true checkedBatch405.2.2.1

theorem next408 : fastNext 7 [2, 1, 4, 0, 3, 6, 5, 7] = [[[2], [1, 4], [0, 3], [6], [5], [7]], [[2], [1, 4], [0], [3, 6], [5], [7]], [[2], [1], [4], [0, 3, 6], [5], [7]], [[2], [1], [4], [0, 3, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch405.2.2.2.1

theorem checked409 : fastSearch 7 11 [2, 1, 0, 4, 6, 3, 5, 7] = out409 :=
  of_decide_eq_true checkedBatch405.2.2.2.2

def out410 : List Schedule := []

def out411 : List Schedule := []

def out412 : List Schedule := []

def out413 : List Schedule := []

def out414 : List Schedule := []

private theorem checkedBatch410 :
    (decide (fastSearch 7 10 [4, 2, 1, 0, 6, 3, 5, 7] = out410) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 4, 6, 0, 3, 5, 7] = out411) = true) ∧
    (decide (fastSearch 7 9 [4, 1, 6, 2, 0, 3, 5, 7] = out412) = true) ∧
    (decide (fastSearch 7 9 [4, 1, 2, 6, 3, 0, 5, 7] = out413) = true) ∧
    (decide (fastSearch 7 9 [1, 4, 6, 2, 3, 0, 5, 7] = out414) = true) := by decide +kernel

theorem checked410 : fastSearch 7 10 [4, 2, 1, 0, 6, 3, 5, 7] = out410 :=
  of_decide_eq_true checkedBatch410.1

theorem checked411 : fastSearch 7 10 [2, 1, 4, 6, 0, 3, 5, 7] = out411 :=
  of_decide_eq_true checkedBatch410.2.1

theorem checked412 : fastSearch 7 9 [4, 1, 6, 2, 0, 3, 5, 7] = out412 :=
  of_decide_eq_true checkedBatch410.2.2.1

theorem checked413 : fastSearch 7 9 [4, 1, 2, 6, 3, 0, 5, 7] = out413 :=
  of_decide_eq_true checkedBatch410.2.2.2.1

theorem checked414 : fastSearch 7 9 [1, 4, 6, 2, 3, 0, 5, 7] = out414 :=
  of_decide_eq_true checkedBatch410.2.2.2.2

def out415 : List Schedule := []

def out416 : List Schedule := []

def out417 : List Schedule := []

def out418 : List Schedule := []

def out419 : List Schedule := []

private theorem checkedBatch415 :
    (decide (fastSearch 7 9 [4, 1, 2, 6, 0, 5, 3, 7] = out415) = true) ∧
    (decide (fastSearch 7 9 [1, 4, 6, 2, 0, 5, 3, 7] = out416) = true) ∧
    (decide (fastSearch 7 9 [1, 4, 2, 6, 5, 3, 0, 7] = out417) = true) ∧
    (decide (fastSearch 7 9 [4, 1, 6, 2, 5, 3, 0, 7] = out418) = true) ∧
    (decide (fastSearch 7 9 [4, 1, 6, 2, 3, 0, 7, 5] = out419) = true) := by decide +kernel

theorem checked415 : fastSearch 7 9 [4, 1, 2, 6, 0, 5, 3, 7] = out415 :=
  of_decide_eq_true checkedBatch415.1

theorem checked416 : fastSearch 7 9 [1, 4, 6, 2, 0, 5, 3, 7] = out416 :=
  of_decide_eq_true checkedBatch415.2.1

theorem checked417 : fastSearch 7 9 [1, 4, 2, 6, 5, 3, 0, 7] = out417 :=
  of_decide_eq_true checkedBatch415.2.2.1

theorem checked418 : fastSearch 7 9 [4, 1, 6, 2, 5, 3, 0, 7] = out418 :=
  of_decide_eq_true checkedBatch415.2.2.2.1

theorem checked419 : fastSearch 7 9 [4, 1, 6, 2, 3, 0, 7, 5] = out419 :=
  of_decide_eq_true checkedBatch415.2.2.2.2

end MarkedDeterminantCoverage7
