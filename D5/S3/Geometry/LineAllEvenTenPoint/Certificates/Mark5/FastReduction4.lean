/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction4
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction4.checked80
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out80 : List Schedule := []

def out81 : List Schedule := []

def out82 : List Schedule := []

def out84 : List Schedule := []

private theorem checkedBatch80 :
    (decide (fastSearch 5 10 [1, 3, 0, 4, 7, 5, 6, 2] = out80) = true) ∧
    (decide (fastSearch 5 10 [1, 0, 4, 3, 7, 5, 6, 2] = out81) = true) ∧
    (decide (fastSearch 5 10 [1, 0, 3, 7, 4, 5, 6, 2] = out82) = true) ∧
    (decide (fastNext 5 [1, 0, 3, 4, 7, 5, 2, 6] = [[[1], [0, 3, 4], [7], [5], [2], [6]],
      [[1], [0, 3], [4, 7], [5], [2], [6]],
      [[1], [0], [3, 4, 7], [5], [2], [6]],
      [[1], [0, 3], [4], [7], [5], [2, 6]],
      [[1], [0], [3, 4], [7], [5], [2, 6]],
      [[1], [0], [3], [4, 7], [5], [2, 6]]]) = true) ∧
    (decide (fastSearch 5 11 [1, 4, 3, 0, 7, 5, 2, 6] = out84) = true) := by decide +kernel

theorem checked80 : fastSearch 5 10 [1, 3, 0, 4, 7, 5, 6, 2] = out80 :=
  of_decide_eq_true checkedBatch80.1

theorem checked81 : fastSearch 5 10 [1, 0, 4, 3, 7, 5, 6, 2] = out81 :=
  of_decide_eq_true checkedBatch80.2.1

theorem checked82 : fastSearch 5 10 [1, 0, 3, 7, 4, 5, 6, 2] = out82 :=
  of_decide_eq_true checkedBatch80.2.2.1

theorem next83 : fastNext 5 [1, 0, 3, 4, 7, 5, 2, 6] = [[[1], [0, 3, 4], [7], [5], [2], [6]], [[1], [0, 3], [4, 7], [5], [2], [6]], [[1], [0], [3, 4, 7], [5], [2], [6]], [[1], [0, 3], [4], [7], [5], [2, 6]], [[1], [0], [3, 4], [7], [5], [2, 6]], [[1], [0], [3], [4, 7], [5], [2, 6]]] :=
  of_decide_eq_true checkedBatch80.2.2.2.1

theorem checked84 : fastSearch 5 11 [1, 4, 3, 0, 7, 5, 2, 6] = out84 :=
  of_decide_eq_true checkedBatch80.2.2.2.2

def out86 : List Schedule := []

def out87 : List Schedule := []

def out88 : List Schedule := []

def out89 : List Schedule := []

private theorem checkedBatch85 :
    (decide (fastNext 5 [1, 0, 3, 4, 2, 5, 7, 6] = [[[1], [0, 3, 4], [2], [5], [7], [6]],
      [[1], [0, 3, 4], [2, 5], [7], [6]],
      [[1], [0, 3, 4], [2], [5, 7], [6]],
      [[1], [0], [3], [4], [2, 5, 7], [6]],
      [[1], [0, 3, 4], [2, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 5 12 [1, 3, 0, 5, 4, 2, 7, 6] = out86) = true) ∧
    (decide (fastSearch 5 11 [3, 1, 0, 4, 7, 2, 6, 5] = out87) = true) ∧
    (decide (fastSearch 5 10 [4, 3, 1, 0, 7, 2, 6, 5] = out88) = true) ∧
    (decide (fastSearch 5 10 [3, 1, 4, 7, 0, 2, 6, 5] = out89) = true) := by decide +kernel

theorem next85 : fastNext 5 [1, 0, 3, 4, 2, 5, 7, 6] = [[[1], [0, 3, 4], [2], [5], [7], [6]], [[1], [0, 3, 4], [2, 5], [7], [6]], [[1], [0, 3, 4], [2], [5, 7], [6]], [[1], [0], [3], [4], [2, 5, 7], [6]], [[1], [0, 3, 4], [2, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch85.1

theorem checked86 : fastSearch 5 12 [1, 3, 0, 5, 4, 2, 7, 6] = out86 :=
  of_decide_eq_true checkedBatch85.2.1

theorem checked87 : fastSearch 5 11 [3, 1, 0, 4, 7, 2, 6, 5] = out87 :=
  of_decide_eq_true checkedBatch85.2.2.1

theorem checked88 : fastSearch 5 10 [4, 3, 1, 0, 7, 2, 6, 5] = out88 :=
  of_decide_eq_true checkedBatch85.2.2.2.1

theorem checked89 : fastSearch 5 10 [3, 1, 4, 7, 0, 2, 6, 5] = out89 :=
  of_decide_eq_true checkedBatch85.2.2.2.2

def out90 : List Schedule := []

def out91 : List Schedule := []

def out92 : List Schedule := []

def out93 : List Schedule := []

def out94 : List Schedule := []

private theorem checkedBatch90 :
    (decide (fastSearch 5 10 [1, 4, 3, 7, 0, 2, 6, 5] = out90) = true) ∧
    (decide (fastSearch 5 10 [3, 1, 4, 0, 7, 6, 2, 5] = out91) = true) ∧
    (decide (fastSearch 5 10 [1, 4, 3, 0, 7, 6, 2, 5] = out92) = true) ∧
    (decide (fastSearch 5 10 [1, 3, 4, 7, 0, 6, 2, 5] = out93) = true) ∧
    (decide (fastSearch 5 10 [4, 3, 1, 7, 0, 6, 2, 5] = out94) = true) := by decide +kernel

theorem checked90 : fastSearch 5 10 [1, 4, 3, 7, 0, 2, 6, 5] = out90 :=
  of_decide_eq_true checkedBatch90.1

theorem checked91 : fastSearch 5 10 [3, 1, 4, 0, 7, 6, 2, 5] = out91 :=
  of_decide_eq_true checkedBatch90.2.1

theorem checked92 : fastSearch 5 10 [1, 4, 3, 0, 7, 6, 2, 5] = out92 :=
  of_decide_eq_true checkedBatch90.2.2.1

theorem checked93 : fastSearch 5 10 [1, 3, 4, 7, 0, 6, 2, 5] = out93 :=
  of_decide_eq_true checkedBatch90.2.2.2.1

theorem checked94 : fastSearch 5 10 [4, 3, 1, 7, 0, 6, 2, 5] = out94 :=
  of_decide_eq_true checkedBatch90.2.2.2.2

def out97 : List Schedule := []

def out98 : List Schedule := []

def out99 : List Schedule := []

private theorem checkedBatch95 :
    (decide (fastNext 5 [1, 3, 4, 0, 7, 2, 6, 5] = [[[1, 3, 4], [0], [7], [2], [6], [5]],
      [[1, 3], [4], [0, 7], [2], [6], [5]],
      [[1], [3, 4], [0, 7], [2], [6], [5]],
      [[1, 3], [4], [0], [7], [2, 6], [5]],
      [[1], [3, 4], [0], [7], [2, 6], [5]],
      [[1], [3], [4], [0, 7], [2, 6], [5]],
      [[1, 3, 4], [0, 7], [2, 6], [5]]]) = true) ∧
    (decide (fastNext 5 [1, 3, 0, 4, 2, 7, 6, 5] = [[[1, 3], [0, 4], [2], [7], [6], [5]],
      [[1, 3], [0], [4], [2, 7], [6], [5]],
      [[1], [3], [0, 4], [2, 7], [6], [5]]]) = true) ∧
    (decide (fastSearch 5 12 [1, 3, 0, 2, 7, 6, 5, 4] = out97) = true) ∧
    (decide (fastSearch 5 12 [1, 0, 3, 7, 6, 5, 4, 2] = out98) = true) ∧
    (decide (fastSearch 5 12 [1, 3, 0, 7, 6, 5, 4, 2] = out99) = true) := by decide +kernel

theorem next95 : fastNext 5 [1, 3, 4, 0, 7, 2, 6, 5] = [[[1, 3, 4], [0], [7], [2], [6], [5]], [[1, 3], [4], [0, 7], [2], [6], [5]], [[1], [3, 4], [0, 7], [2], [6], [5]], [[1, 3], [4], [0], [7], [2, 6], [5]], [[1], [3, 4], [0], [7], [2, 6], [5]], [[1], [3], [4], [0, 7], [2, 6], [5]], [[1, 3, 4], [0, 7], [2, 6], [5]]] :=
  of_decide_eq_true checkedBatch95.1

theorem next96 : fastNext 5 [1, 3, 0, 4, 2, 7, 6, 5] = [[[1, 3], [0, 4], [2], [7], [6], [5]], [[1, 3], [0], [4], [2, 7], [6], [5]], [[1], [3], [0, 4], [2, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch95.2.1

theorem checked97 : fastSearch 5 12 [1, 3, 0, 2, 7, 6, 5, 4] = out97 :=
  of_decide_eq_true checkedBatch95.2.2.1

theorem checked98 : fastSearch 5 12 [1, 0, 3, 7, 6, 5, 4, 2] = out98 :=
  of_decide_eq_true checkedBatch95.2.2.2.1

theorem checked99 : fastSearch 5 12 [1, 3, 0, 7, 6, 5, 4, 2] = out99 :=
  of_decide_eq_true checkedBatch95.2.2.2.2

end MarkedDeterminantCoverage5
