/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction4
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction4.checked80
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out80 : List Schedule := []

def out81 : List Schedule := []

def out82 : List Schedule := []

def out83 : List Schedule := []

def out84 : List Schedule := []

private theorem checkedBatch80 :
    (decide (fastSearch 2 12 [1, 2, 0, 4, 3, 7, 6, 5] = out80) = true) ∧
    (decide (fastSearch 2 12 [1, 0, 4, 2, 3, 7, 6, 5] = out81) = true) ∧
    (decide (fastSearch 2 12 [1, 4, 2, 0, 3, 7, 6, 5] = out82) = true) ∧
    (decide (fastSearch 2 12 [1, 2, 0, 4, 7, 6, 5, 3] = out83) = true) ∧
    (decide (fastSearch 2 12 [1, 0, 4, 2, 7, 6, 5, 3] = out84) = true) := by decide +kernel

theorem checked80 : fastSearch 2 12 [1, 2, 0, 4, 3, 7, 6, 5] = out80 :=
  of_decide_eq_true checkedBatch80.1

theorem checked81 : fastSearch 2 12 [1, 0, 4, 2, 3, 7, 6, 5] = out81 :=
  of_decide_eq_true checkedBatch80.2.1

theorem checked82 : fastSearch 2 12 [1, 4, 2, 0, 3, 7, 6, 5] = out82 :=
  of_decide_eq_true checkedBatch80.2.2.1

theorem checked83 : fastSearch 2 12 [1, 2, 0, 4, 7, 6, 5, 3] = out83 :=
  of_decide_eq_true checkedBatch80.2.2.2.1

theorem checked84 : fastSearch 2 12 [1, 0, 4, 2, 7, 6, 5, 3] = out84 :=
  of_decide_eq_true checkedBatch80.2.2.2.2

def out85 : List Schedule := []

def out87 : List Schedule := []

def out88 : List Schedule := []

def out89 : List Schedule := []

private theorem checkedBatch85 :
    (decide (fastSearch 2 12 [1, 4, 2, 0, 7, 6, 5, 3] = out85) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 4, 3, 5, 6, 7] = [[[1], [0, 2, 4], [3], [5], [6], [7]],
      [[1], [0], [2], [4], [3, 5, 6], [7]],
      [[1], [0, 2], [4], [3, 5, 6], [7]],
      [[1], [0], [2, 4], [3, 5, 6], [7]],
      [[1], [0, 2, 4], [3, 5, 6], [7]],
      [[1], [0], [2], [4], [3, 5], [6, 7]],
      [[1], [0, 2, 4], [3, 5], [6, 7]],
      [[1], [0], [2], [4], [3], [5, 6, 7]],
      [[1], [0, 2], [4], [3], [5, 6, 7]],
      [[1], [0], [2, 4], [3], [5, 6, 7]],
      [[1], [0, 2, 4], [3], [5, 6, 7]],
      [[1], [0, 2], [4], [3, 5, 6, 7]],
      [[1], [0], [2, 4], [3, 5, 6, 7]],
      [[1], [0, 2, 4], [3, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 2 13 [4, 3, 2, 1, 0, 5, 6, 7] = out87) = true) ∧
    (decide (fastSearch 2 11 [3, 1, 2, 5, 0, 4, 6, 7] = out88) = true) ∧
    (decide (fastSearch 2 11 [3, 1, 2, 0, 5, 6, 4, 7] = out89) = true) := by decide +kernel

theorem checked85 : fastSearch 2 12 [1, 4, 2, 0, 7, 6, 5, 3] = out85 :=
  of_decide_eq_true checkedBatch85.1

theorem next86 : fastNext 2 [1, 0, 2, 4, 3, 5, 6, 7] = [[[1], [0, 2, 4], [3], [5], [6], [7]], [[1], [0], [2], [4], [3, 5, 6], [7]], [[1], [0, 2], [4], [3, 5, 6], [7]], [[1], [0], [2, 4], [3, 5, 6], [7]], [[1], [0, 2, 4], [3, 5, 6], [7]], [[1], [0], [2], [4], [3, 5], [6, 7]], [[1], [0, 2, 4], [3, 5], [6, 7]], [[1], [0], [2], [4], [3], [5, 6, 7]], [[1], [0, 2], [4], [3], [5, 6, 7]], [[1], [0], [2, 4], [3], [5, 6, 7]], [[1], [0, 2, 4], [3], [5, 6, 7]], [[1], [0, 2], [4], [3, 5, 6, 7]], [[1], [0], [2, 4], [3, 5, 6, 7]], [[1], [0, 2, 4], [3, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch85.2.1

theorem checked87 : fastSearch 2 13 [4, 3, 2, 1, 0, 5, 6, 7] = out87 :=
  of_decide_eq_true checkedBatch85.2.2.1

theorem checked88 : fastSearch 2 11 [3, 1, 2, 5, 0, 4, 6, 7] = out88 :=
  of_decide_eq_true checkedBatch85.2.2.2.1

theorem checked89 : fastSearch 2 11 [3, 1, 2, 0, 5, 6, 4, 7] = out89 :=
  of_decide_eq_true checkedBatch85.2.2.2.2

def out90 : List Schedule := []

def out91 : List Schedule := []

def out92 : List Schedule := [[[[1], [3], [2, 5], [0, 4, 7], [6]], [[1, 3, 5], [2, 7], [4], [0], [6]], [[5], [3], [1, 7], [2], [4], [0, 6]], [[5], [3, 7], [1, 2, 4, 6], [0]], [[5, 7], [3, 6], [4], [2], [1], [0]], [[7], [5, 6], [3, 4], [2], [1], [0]]]]

def out93 : List Schedule := []

def out94 : List Schedule := []

private theorem checkedBatch90 :
    (decide (fastSearch 2 11 [1, 3, 2, 5, 0, 6, 4, 7] = out90) = true) ∧
    (decide (fastSearch 2 11 [3, 1, 2, 0, 5, 4, 7, 6] = out91) = true) ∧
    (decide (fastSearch 2 11 [1, 3, 2, 5, 0, 4, 7, 6] = out92) = true) ∧
    (decide (fastSearch 2 11 [1, 3, 2, 0, 5, 7, 6, 4] = out93) = true) ∧
    (decide (fastSearch 2 11 [3, 1, 2, 5, 0, 7, 6, 4] = out94) = true) := by decide +kernel

theorem checked90 : fastSearch 2 11 [1, 3, 2, 5, 0, 6, 4, 7] = out90 :=
  of_decide_eq_true checkedBatch90.1

theorem checked91 : fastSearch 2 11 [3, 1, 2, 0, 5, 4, 7, 6] = out91 :=
  of_decide_eq_true checkedBatch90.2.1

theorem checked92 : fastSearch 2 11 [1, 3, 2, 5, 0, 4, 7, 6] = out92 :=
  of_decide_eq_true checkedBatch90.2.2.1

theorem checked93 : fastSearch 2 11 [1, 3, 2, 0, 5, 7, 6, 4] = out93 :=
  of_decide_eq_true checkedBatch90.2.2.2.1

theorem checked94 : fastSearch 2 11 [3, 1, 2, 5, 0, 7, 6, 4] = out94 :=
  of_decide_eq_true checkedBatch90.2.2.2.2

def out96 : List Schedule := []

def out97 : List Schedule := []

def out98 : List Schedule := []

def out99 : List Schedule := []

private theorem checkedBatch95 :
    (decide (fastNext 2 [1, 3, 2, 0, 5, 4, 6, 7] = [[[1, 3], [2], [0, 5], [4], [6], [7]],
      [[1, 3], [2], [0], [5], [4, 6], [7]],
      [[1], [3], [2], [0, 5], [4, 6], [7]],
      [[1, 3], [2], [0], [5], [4], [6, 7]],
      [[1], [3], [2], [0, 5], [4], [6, 7]],
      [[1], [3], [2], [0], [5], [4, 6, 7]],
      [[1, 3], [2], [0, 5], [4, 6, 7]]]) = true) ∧
    (decide (fastSearch 2 10 [5, 1, 2, 3, 0, 6, 4, 7] = out96) = true) ∧
    (decide (fastSearch 2 10 [5, 1, 2, 0, 6, 3, 4, 7] = out97) = true) ∧
    (decide (fastSearch 2 10 [1, 5, 2, 6, 3, 0, 4, 7] = out98) = true) ∧
    (decide (fastSearch 2 10 [5, 1, 2, 0, 3, 6, 7, 4] = out99) = true) := by decide +kernel

theorem next95 : fastNext 2 [1, 3, 2, 0, 5, 4, 6, 7] = [[[1, 3], [2], [0, 5], [4], [6], [7]], [[1, 3], [2], [0], [5], [4, 6], [7]], [[1], [3], [2], [0, 5], [4, 6], [7]], [[1, 3], [2], [0], [5], [4], [6, 7]], [[1], [3], [2], [0, 5], [4], [6, 7]], [[1], [3], [2], [0], [5], [4, 6, 7]], [[1, 3], [2], [0, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch95.1

theorem checked96 : fastSearch 2 10 [5, 1, 2, 3, 0, 6, 4, 7] = out96 :=
  of_decide_eq_true checkedBatch95.2.1

theorem checked97 : fastSearch 2 10 [5, 1, 2, 0, 6, 3, 4, 7] = out97 :=
  of_decide_eq_true checkedBatch95.2.2.1

theorem checked98 : fastSearch 2 10 [1, 5, 2, 6, 3, 0, 4, 7] = out98 :=
  of_decide_eq_true checkedBatch95.2.2.2.1

theorem checked99 : fastSearch 2 10 [5, 1, 2, 0, 3, 6, 7, 4] = out99 :=
  of_decide_eq_true checkedBatch95.2.2.2.2

end MarkedDeterminantCoverage2
