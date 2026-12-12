/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction20
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction20.checked400
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out400 : List Schedule := []

def out401 : List Schedule := []

def out402 : List Schedule := []

def out403 : List Schedule := [[[[2], [0, 6], [5], [3], [1, 7], [4]], [[2], [6], [0, 5], [3], [7], [1, 4]], [[2], [6], [5], [0, 3, 7], [4], [1]], [[2, 6], [5], [7], [3], [0, 4], [1]], [[6], [2, 5, 7], [3], [4], [0], [1]], [[6], [7], [5], [2, 3, 4], [0], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]], [[[2], [0, 6], [5], [3], [1, 7], [4]], [[2], [6], [0, 5], [3], [7], [1, 4]], [[2], [6], [5], [0, 3, 7], [4], [1]], [[2, 6], [5], [7], [3], [0, 4], [1]], [[6], [2, 5, 7], [3], [4], [0], [1]], [[6, 7], [5], [2], [3], [4], [0, 1]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [0, 6], [5], [3], [1, 7], [4]], [[2], [6], [0, 5], [3], [7], [1, 4]], [[2], [6], [5], [0, 3, 7], [4], [1]], [[2, 6], [5], [7], [3], [0, 4], [1]], [[6], [2, 5, 7], [3], [4], [0], [1]], [[6, 7], [5], [2, 3, 4], [0, 1]]], [[[2], [0, 6], [5], [3], [1, 7], [4]], [[2], [6], [0, 5], [3], [7], [1, 4]], [[2], [6], [5], [0, 3, 7], [4], [1]], [[2], [6], [5, 7], [3], [0, 4], [1]], [[2, 6, 7], [5], [3], [4], [0], [1]], [[7], [6], [2, 5], [3], [4], [0, 1]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

def out404 : List Schedule := []

private theorem checkedBatch400 :
    (decide (fastSearch 3 11 [2, 5, 3, 1, 0, 6, 7, 4] = out400) = true) ∧
    (decide (fastSearch 3 11 [2, 0, 1, 3, 6, 5, 7, 4] = out401) = true) ∧
    (decide (fastSearch 3 11 [2, 3, 1, 0, 6, 5, 7, 4] = out402) = true) ∧
    (decide (fastSearch 3 11 [2, 0, 6, 5, 3, 1, 7, 4] = out403) = true) ∧
    (decide (fastSearch 3 11 [2, 6, 5, 3, 1, 0, 7, 4] = out404) = true) := by decide +kernel

theorem checked400 : fastSearch 3 11 [2, 5, 3, 1, 0, 6, 7, 4] = out400 :=
  of_decide_eq_true checkedBatch400.1

theorem checked401 : fastSearch 3 11 [2, 0, 1, 3, 6, 5, 7, 4] = out401 :=
  of_decide_eq_true checkedBatch400.2.1

theorem checked402 : fastSearch 3 11 [2, 3, 1, 0, 6, 5, 7, 4] = out402 :=
  of_decide_eq_true checkedBatch400.2.2.1

theorem checked403 : fastSearch 3 11 [2, 0, 6, 5, 3, 1, 7, 4] = out403 :=
  of_decide_eq_true checkedBatch400.2.2.2.1

theorem checked404 : fastSearch 3 11 [2, 6, 5, 3, 1, 0, 7, 4] = out404 :=
  of_decide_eq_true checkedBatch400.2.2.2.2

def out406 : List Schedule := []

def out407 : List Schedule := []

def out408 : List Schedule := []

def out409 : List Schedule := []

private theorem checkedBatch405 :
    (decide (fastNext 3 [2, 0, 1, 3, 5, 6, 4, 7] = [[[2], [0], [1, 3, 5], [6], [4], [7]],
      [[2], [0, 1], [3], [5, 6], [4], [7]],
      [[2], [0, 1, 3, 5, 6], [4], [7]],
      [[2], [0, 1], [3], [5], [6], [4, 7]],
      [[2], [0, 1, 3, 5], [6], [4, 7]],
      [[2], [0], [1], [3], [5, 6], [4, 7]],
      [[2], [0, 1, 3], [5, 6], [4, 7]],
      [[2], [0, 1], [3, 5, 6], [4, 7]],
      [[2], [0], [1, 3, 5, 6], [4, 7]],
      [[2], [0, 1, 3, 5, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 3 9 [6, 5, 2, 3, 0, 1, 4, 7] = out406) = true) ∧
    (decide (fastSearch 3 9 [5, 2, 6, 3, 1, 0, 4, 7] = out407) = true) ∧
    (decide (fastSearch 3 9 [2, 6, 5, 3, 1, 0, 4, 7] = out408) = true) ∧
    (decide (fastSearch 3 9 [2, 6, 5, 3, 0, 4, 1, 7] = out409) = true) := by decide +kernel

theorem next405 : fastNext 3 [2, 0, 1, 3, 5, 6, 4, 7] = [[[2], [0], [1, 3, 5], [6], [4], [7]], [[2], [0, 1], [3], [5, 6], [4], [7]], [[2], [0, 1, 3, 5, 6], [4], [7]], [[2], [0, 1], [3], [5], [6], [4, 7]], [[2], [0, 1, 3, 5], [6], [4, 7]], [[2], [0], [1], [3], [5, 6], [4, 7]], [[2], [0, 1, 3], [5, 6], [4, 7]], [[2], [0, 1], [3, 5, 6], [4, 7]], [[2], [0], [1, 3, 5, 6], [4, 7]], [[2], [0, 1, 3, 5, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch405.1

theorem checked406 : fastSearch 3 9 [6, 5, 2, 3, 0, 1, 4, 7] = out406 :=
  of_decide_eq_true checkedBatch405.2.1

theorem checked407 : fastSearch 3 9 [5, 2, 6, 3, 1, 0, 4, 7] = out407 :=
  of_decide_eq_true checkedBatch405.2.2.1

theorem checked408 : fastSearch 3 9 [2, 6, 5, 3, 1, 0, 4, 7] = out408 :=
  of_decide_eq_true checkedBatch405.2.2.2.1

theorem checked409 : fastSearch 3 9 [2, 6, 5, 3, 0, 4, 1, 7] = out409 :=
  of_decide_eq_true checkedBatch405.2.2.2.2

def out410 : List Schedule := []

def out411 : List Schedule := []

def out412 : List Schedule := []

def out413 : List Schedule := []

def out414 : List Schedule := []

private theorem checkedBatch410 :
    (decide (fastSearch 3 9 [2, 5, 6, 3, 4, 1, 0, 7] = out410) = true) ∧
    (decide (fastSearch 3 9 [6, 5, 2, 3, 4, 1, 0, 7] = out411) = true) ∧
    (decide (fastSearch 3 9 [2, 6, 5, 3, 0, 1, 7, 4] = out412) = true) ∧
    (decide (fastSearch 3 9 [2, 5, 6, 3, 1, 0, 7, 4] = out413) = true) ∧
    (decide (fastSearch 3 9 [6, 5, 2, 3, 1, 0, 7, 4] = out414) = true) := by decide +kernel

theorem checked410 : fastSearch 3 9 [2, 5, 6, 3, 4, 1, 0, 7] = out410 :=
  of_decide_eq_true checkedBatch410.1

theorem checked411 : fastSearch 3 9 [6, 5, 2, 3, 4, 1, 0, 7] = out411 :=
  of_decide_eq_true checkedBatch410.2.1

theorem checked412 : fastSearch 3 9 [2, 6, 5, 3, 0, 1, 7, 4] = out412 :=
  of_decide_eq_true checkedBatch410.2.2.1

theorem checked413 : fastSearch 3 9 [2, 5, 6, 3, 1, 0, 7, 4] = out413 :=
  of_decide_eq_true checkedBatch410.2.2.2.1

theorem checked414 : fastSearch 3 9 [6, 5, 2, 3, 1, 0, 7, 4] = out414 :=
  of_decide_eq_true checkedBatch410.2.2.2.2

def out415 : List Schedule := []

def out416 : List Schedule := []

def out418 : List Schedule := [[[[5], [2, 6], [3], [0], [4], [1, 7]], [[5], [6], [2], [3], [0, 4, 7], [1]], [[5], [6], [2, 3, 7], [4], [0], [1]], [[5], [6], [7], [3], [2, 4], [0, 1]], [[5, 6, 7], [3, 4], [2], [1], [0]]], [[[5], [2], [6], [3], [0, 4], [1, 7]], [[5], [2, 6], [3], [4], [0, 7], [1]], [[5], [6], [2, 3, 4, 7], [0, 1]], [[5, 6, 7], [4], [3], [2], [1], [0]]]]

def out419 : List Schedule := []

private theorem checkedBatch415 :
    (decide (fastSearch 3 9 [6, 5, 2, 3, 0, 7, 4, 1] = out415) = true) ∧
    (decide (fastSearch 3 9 [6, 5, 2, 3, 7, 4, 1, 0] = out416) = true) ∧
    (decide (fastNext 3 [2, 5, 6, 3, 0, 1, 4, 7] = [[[2, 5, 6], [3], [0], [1], [4], [7]],
      [[2, 5], [6], [3], [0, 1], [4], [7]],
      [[2], [5, 6], [3], [0, 1], [4], [7]],
      [[2, 5], [6], [3], [0], [1, 4], [7]],
      [[2], [5, 6], [3], [0], [1, 4], [7]],
      [[2], [5], [6], [3], [0, 1, 4], [7]],
      [[2, 5, 6], [3], [0, 1, 4], [7]],
      [[2, 5], [6], [3], [0], [1], [4, 7]],
      [[2], [5, 6], [3], [0], [1], [4, 7]],
      [[2], [5], [6], [3], [0, 1], [4, 7]],
      [[2, 5, 6], [3], [0, 1], [4, 7]],
      [[2], [5], [6], [3], [0], [1, 4, 7]],
      [[2, 5, 6], [3], [0], [1, 4, 7]],
      [[2, 5, 6], [3], [0, 1, 4, 7]]]) = true) ∧
    (decide (fastSearch 3 10 [5, 2, 6, 3, 0, 4, 1, 7] = out418) = true) ∧
    (decide (fastSearch 3 10 [5, 2, 0, 3, 6, 1, 7, 4] = out419) = true) := by decide +kernel

theorem checked415 : fastSearch 3 9 [6, 5, 2, 3, 0, 7, 4, 1] = out415 :=
  of_decide_eq_true checkedBatch415.1

theorem checked416 : fastSearch 3 9 [6, 5, 2, 3, 7, 4, 1, 0] = out416 :=
  of_decide_eq_true checkedBatch415.2.1

theorem next417 : fastNext 3 [2, 5, 6, 3, 0, 1, 4, 7] = [[[2, 5, 6], [3], [0], [1], [4], [7]], [[2, 5], [6], [3], [0, 1], [4], [7]], [[2], [5, 6], [3], [0, 1], [4], [7]], [[2, 5], [6], [3], [0], [1, 4], [7]], [[2], [5, 6], [3], [0], [1, 4], [7]], [[2], [5], [6], [3], [0, 1, 4], [7]], [[2, 5, 6], [3], [0, 1, 4], [7]], [[2, 5], [6], [3], [0], [1], [4, 7]], [[2], [5, 6], [3], [0], [1], [4, 7]], [[2], [5], [6], [3], [0, 1], [4, 7]], [[2, 5, 6], [3], [0, 1], [4, 7]], [[2], [5], [6], [3], [0], [1, 4, 7]], [[2, 5, 6], [3], [0], [1, 4, 7]], [[2, 5, 6], [3], [0, 1, 4, 7]]] :=
  of_decide_eq_true checkedBatch415.2.2.1

theorem checked418 : fastSearch 3 10 [5, 2, 6, 3, 0, 4, 1, 7] = out418 :=
  of_decide_eq_true checkedBatch415.2.2.2.1

theorem checked419 : fastSearch 3 10 [5, 2, 0, 3, 6, 1, 7, 4] = out419 :=
  of_decide_eq_true checkedBatch415.2.2.2.2

end MarkedDeterminantCoverage3
