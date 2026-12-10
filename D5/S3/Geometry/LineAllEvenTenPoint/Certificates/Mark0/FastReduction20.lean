/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction20
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction20.checked400
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out400 : List Schedule := []

def out401 : List Schedule := []

def out402 : List Schedule := []

def out403 : List Schedule := []

def out404 : List Schedule := []

private theorem checkedBatch400 :
    (decide (fastSearch 0 10 [0, 5, 3, 2, 1, 7, 4, 6] = out400) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 5, 7, 1, 4, 6] = out401) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 2, 7, 3, 1, 4, 6] = out402) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 2, 3, 7, 4, 1, 6] = out403) = true) ∧
    (decide (fastSearch 0 9 [0, 2, 5, 7, 3, 4, 1, 6] = out404) = true) := by decide +kernel

theorem checked400 : fastSearch 0 10 [0, 5, 3, 2, 1, 7, 4, 6] = out400 :=
  of_decide_eq_true checkedBatch400.1

theorem checked401 : fastSearch 0 10 [0, 3, 2, 5, 7, 1, 4, 6] = out401 :=
  of_decide_eq_true checkedBatch400.2.1

theorem checked402 : fastSearch 0 9 [0, 5, 2, 7, 3, 1, 4, 6] = out402 :=
  of_decide_eq_true checkedBatch400.2.2.1

theorem checked403 : fastSearch 0 9 [0, 5, 2, 3, 7, 4, 1, 6] = out403 :=
  of_decide_eq_true checkedBatch400.2.2.2.1

theorem checked404 : fastSearch 0 9 [0, 2, 5, 7, 3, 4, 1, 6] = out404 :=
  of_decide_eq_true checkedBatch400.2.2.2.2

def out405 : List Schedule := []

def out406 : List Schedule := []

def out407 : List Schedule := []

def out408 : List Schedule := []

def out409 : List Schedule := []

private theorem checkedBatch405 :
    (decide (fastSearch 0 9 [5, 2, 0, 7, 3, 4, 1, 6] = out405) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 2, 3, 7, 1, 6, 4] = out406) = true) ∧
    (decide (fastSearch 0 9 [0, 2, 5, 7, 3, 1, 6, 4] = out407) = true) ∧
    (decide (fastSearch 0 9 [5, 2, 0, 7, 3, 1, 6, 4] = out408) = true) ∧
    (decide (fastSearch 0 9 [0, 2, 5, 3, 7, 6, 4, 1] = out409) = true) := by decide +kernel

theorem checked405 : fastSearch 0 9 [5, 2, 0, 7, 3, 4, 1, 6] = out405 :=
  of_decide_eq_true checkedBatch405.1

theorem checked406 : fastSearch 0 9 [0, 5, 2, 3, 7, 1, 6, 4] = out406 :=
  of_decide_eq_true checkedBatch405.2.1

theorem checked407 : fastSearch 0 9 [0, 2, 5, 7, 3, 1, 6, 4] = out407 :=
  of_decide_eq_true checkedBatch405.2.2.1

theorem checked408 : fastSearch 0 9 [5, 2, 0, 7, 3, 1, 6, 4] = out408 :=
  of_decide_eq_true checkedBatch405.2.2.2.1

theorem checked409 : fastSearch 0 9 [0, 2, 5, 3, 7, 6, 4, 1] = out409 :=
  of_decide_eq_true checkedBatch405.2.2.2.2

def out410 : List Schedule := []

def out411 : List Schedule := []

def out412 : List Schedule := []

def out413 : List Schedule := []

private theorem checkedBatch410 :
    (decide (fastSearch 0 9 [2, 0, 5, 3, 7, 6, 4, 1] = out410) = true) ∧
    (decide (fastSearch 0 9 [5, 2, 0, 3, 7, 6, 4, 1] = out411) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 2, 7, 3, 6, 4, 1] = out412) = true) ∧
    (decide (fastSearch 0 9 [5, 2, 0, 7, 3, 6, 4, 1] = out413) = true) ∧
    (decide (fastNext 0 [0, 2, 5, 3, 7, 1, 4, 6] = [[[0], [2, 5], [3, 7], [1], [4], [6]],
      [[0], [2, 5], [3], [7], [1, 4], [6]],
      [[0], [2], [5], [3, 7], [1, 4], [6]],
      [[0, 2, 5], [3, 7], [1, 4], [6]],
      [[0], [2, 5], [3], [7], [1], [4, 6]],
      [[0], [2], [5], [3, 7], [1], [4, 6]],
      [[0, 2, 5], [3, 7], [1], [4, 6]],
      [[0], [2], [5], [3], [7], [1, 4, 6]],
      [[0, 2], [5], [3], [7], [1, 4, 6]],
      [[0, 2, 5], [3], [7], [1, 4, 6]],
      [[0], [2, 5], [3, 7], [1, 4, 6]],
      [[0, 2, 5], [3, 7], [1, 4, 6]]]) = true) := by decide +kernel

theorem checked410 : fastSearch 0 9 [2, 0, 5, 3, 7, 6, 4, 1] = out410 :=
  of_decide_eq_true checkedBatch410.1

theorem checked411 : fastSearch 0 9 [5, 2, 0, 3, 7, 6, 4, 1] = out411 :=
  of_decide_eq_true checkedBatch410.2.1

theorem checked412 : fastSearch 0 9 [0, 5, 2, 7, 3, 6, 4, 1] = out412 :=
  of_decide_eq_true checkedBatch410.2.2.1

theorem checked413 : fastSearch 0 9 [5, 2, 0, 7, 3, 6, 4, 1] = out413 :=
  of_decide_eq_true checkedBatch410.2.2.2.1

theorem next414 : fastNext 0 [0, 2, 5, 3, 7, 1, 4, 6] = [[[0], [2, 5], [3, 7], [1], [4], [6]], [[0], [2, 5], [3], [7], [1, 4], [6]], [[0], [2], [5], [3, 7], [1, 4], [6]], [[0, 2, 5], [3, 7], [1, 4], [6]], [[0], [2, 5], [3], [7], [1], [4, 6]], [[0], [2], [5], [3, 7], [1], [4, 6]], [[0, 2, 5], [3, 7], [1], [4, 6]], [[0], [2], [5], [3], [7], [1, 4, 6]], [[0, 2], [5], [3], [7], [1, 4, 6]], [[0, 2, 5], [3], [7], [1, 4, 6]], [[0], [2, 5], [3, 7], [1, 4, 6]], [[0, 2, 5], [3, 7], [1, 4, 6]]] :=
  of_decide_eq_true checkedBatch410.2.2.2.2

def out415 : List Schedule := []

def out416 : List Schedule := []

def out417 : List Schedule := []

def out418 : List Schedule := []

def out419 : List Schedule := []

private theorem checkedBatch415 :
    (decide (fastSearch 0 10 [5, 3, 2, 0, 7, 1, 4, 6] = out415) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 3, 5, 7, 1, 6, 4] = out416) = true) ∧
    (decide (fastSearch 0 10 [3, 2, 0, 5, 7, 1, 6, 4] = out417) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 5, 3, 7, 1, 6, 4] = out418) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 3, 2, 7, 1, 6, 4] = out419) = true) := by decide +kernel

theorem checked415 : fastSearch 0 10 [5, 3, 2, 0, 7, 1, 4, 6] = out415 :=
  of_decide_eq_true checkedBatch415.1

theorem checked416 : fastSearch 0 10 [0, 2, 3, 5, 7, 1, 6, 4] = out416 :=
  of_decide_eq_true checkedBatch415.2.1

theorem checked417 : fastSearch 0 10 [3, 2, 0, 5, 7, 1, 6, 4] = out417 :=
  of_decide_eq_true checkedBatch415.2.2.1

theorem checked418 : fastSearch 0 10 [2, 0, 5, 3, 7, 1, 6, 4] = out418 :=
  of_decide_eq_true checkedBatch415.2.2.2.1

theorem checked419 : fastSearch 0 10 [0, 5, 3, 2, 7, 1, 6, 4] = out419 :=
  of_decide_eq_true checkedBatch415.2.2.2.2

end MarkedDeterminantCoverage0
