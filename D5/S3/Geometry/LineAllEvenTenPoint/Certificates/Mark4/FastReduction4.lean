/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction4
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction4.next80
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out81 : List Schedule := [[[[1], [0, 5], [3], [4], [2, 7], [6]], [[1, 5], [0, 3], [4], [7], [2], [6]], [[5], [1], [3], [0, 4, 7], [2], [6]], [[5], [1, 3, 7], [4], [0], [2], [6]], [[5], [7], [3], [1, 4], [0, 2, 6]], [[5, 7], [3], [4], [1, 6], [2], [0]], [[7], [5], [3, 4, 6], [1], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [0, 5], [3], [4], [2, 7], [6]], [[1, 5], [0, 3], [4], [7], [2], [6]], [[5], [1], [3], [0, 4, 7], [2], [6]], [[5], [1], [3, 7], [4], [0], [2, 6]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [0, 5], [3], [4], [2, 7], [6]], [[1], [5], [0], [3, 4, 7], [2], [6]], [[1], [5], [0, 7], [4], [3], [2, 6]], [[1, 5, 7], [0, 4], [3], [6], [2]], [[7], [5], [1], [4], [0, 3, 6], [2]], [[7], [5], [1, 4, 6], [3], [0], [2]], [[7], [5], [6], [4], [1, 3], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [0, 5], [3], [4], [2, 7], [6]], [[1, 5], [0, 3, 4, 7], [2], [6]], [[5], [1], [7], [4], [3], [0, 2, 6]], [[5], [1, 7], [4], [3, 6], [2], [0]], [[5], [7], [1, 4, 6], [3], [2], [0]], [[5, 7], [6], [4], [1, 3], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [0, 5], [3], [4], [2, 7], [6]], [[1], [5], [0, 3], [4], [7], [2, 6]], [[1], [5], [3], [0, 4, 7], [6], [2]], [[1, 5], [3, 7], [4], [0], [6], [2]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [0, 5], [3], [4], [2, 7], [6]], [[1], [5], [0, 3], [4], [7], [2, 6]], [[1], [5], [3], [0, 4, 7], [6], [2]], [[1], [5], [3, 7], [4], [0, 6], [2]], [[1, 5, 7], [3], [4], [6], [0], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [0, 5], [3], [4], [2, 7], [6]], [[1, 5], [0, 3, 4, 7], [2, 6]], [[5], [1, 7], [4], [3], [0, 6], [2]], [[5, 7], [1], [4], [3, 6], [0], [2]], [[7], [5], [1, 4, 6], [3], [0], [2]], [[7], [5], [6], [4], [1, 3], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [0, 5], [3], [4], [2, 7], [6]], [[1, 5], [0, 3, 4, 7], [2, 6]], [[5], [1, 7], [4], [3], [0, 6], [2]], [[5], [7], [1], [4], [3, 6], [0, 2]], [[5], [7], [1, 4, 6], [3], [2], [0]], [[5, 7], [6], [4], [1, 3], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

def out82 : List Schedule := [[[[1], [0, 3, 5], [4], [7], [6], [2]], [[1], [5], [3], [0, 4, 7], [6], [2]], [[1, 5], [3, 7], [4], [0], [6], [2]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [0, 3, 5], [4], [7], [6], [2]], [[1], [5], [3], [0, 4, 7], [6], [2]], [[1], [5], [3, 7], [4], [0, 6], [2]], [[1, 5, 7], [3], [4], [6], [0], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

def out83 : List Schedule := [[[[1], [5], [3], [0, 4, 7], [6], [2]], [[1, 5], [3, 7], [4], [0], [6], [2]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [5], [3], [0, 4, 7], [6], [2]], [[1], [5], [3, 7], [4], [0, 6], [2]], [[1, 5, 7], [3], [4], [6], [0], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

private theorem checkedBatch80 :
    (decide (fastNext 4 [1, 3, 0, 5, 4, 2, 7, 6] = [[[1, 3], [0, 5], [4], [2], [7], [6]],
      [[1, 3], [0], [5], [4], [2, 7], [6]],
      [[1], [3], [0, 5], [4], [2, 7], [6]]]) = true) ∧
    (decide (fastSearch 4 11 [1, 0, 5, 3, 4, 2, 7, 6] = out81) = true) ∧
    (decide (fastSearch 4 11 [1, 0, 3, 5, 4, 7, 6, 2] = out82) = true) ∧
    (decide (fastSearch 4 11 [1, 5, 3, 0, 4, 7, 6, 2] = out83) = true) ∧
    (decide (fastNext 4 [1, 0, 3, 5, 4, 2, 6, 7] = [[[1], [0, 3, 5], [4], [2], [6], [7]],
      [[1], [0, 3], [5], [4], [2, 6], [7]],
      [[1], [0], [3, 5], [4], [2, 6], [7]],
      [[1], [0, 3], [5], [4], [2], [6, 7]],
      [[1], [0], [3, 5], [4], [2], [6, 7]],
      [[1], [0], [3], [5], [4], [2, 6, 7]],
      [[1], [0, 3, 5], [4], [2, 6, 7]]]) = true) := by decide +kernel

theorem next80 : fastNext 4 [1, 3, 0, 5, 4, 2, 7, 6] = [[[1, 3], [0, 5], [4], [2], [7], [6]], [[1, 3], [0], [5], [4], [2, 7], [6]], [[1], [3], [0, 5], [4], [2, 7], [6]]] :=
  of_decide_eq_true checkedBatch80.1

theorem checked81 : fastSearch 4 11 [1, 0, 5, 3, 4, 2, 7, 6] = out81 :=
  of_decide_eq_true checkedBatch80.2.1

theorem checked82 : fastSearch 4 11 [1, 0, 3, 5, 4, 7, 6, 2] = out82 :=
  of_decide_eq_true checkedBatch80.2.2.1

theorem checked83 : fastSearch 4 11 [1, 5, 3, 0, 4, 7, 6, 2] = out83 :=
  of_decide_eq_true checkedBatch80.2.2.2.1

theorem next84 : fastNext 4 [1, 0, 3, 5, 4, 2, 6, 7] = [[[1], [0, 3, 5], [4], [2], [6], [7]], [[1], [0, 3], [5], [4], [2, 6], [7]], [[1], [0], [3, 5], [4], [2, 6], [7]], [[1], [0, 3], [5], [4], [2], [6, 7]], [[1], [0], [3, 5], [4], [2], [6, 7]], [[1], [0], [3], [5], [4], [2, 6, 7]], [[1], [0, 3, 5], [4], [2, 6, 7]]] :=
  of_decide_eq_true checkedBatch80.2.2.2.2

def out85 : List Schedule := [[[[3], [1, 2, 6], [4], [0], [5], [7]], [[3], [6], [2], [1, 4], [0, 5, 7]], [[3, 6], [2], [4], [1, 7], [5], [0]], [[6], [3], [2, 4, 7], [1], [5], [0]], [[6], [3, 7], [4], [2], [1, 5], [0]], [[6, 7], [3], [4], [2, 5], [1], [0]], [[7], [6], [3, 4, 5], [2], [1], [0]]], [[[3], [1], [2, 6], [4], [0], [5, 7]], [[3], [1, 6], [2], [4], [0, 7], [5]], [[3], [6], [1], [2, 4, 7], [0], [5]], [[3], [6], [1, 7], [4], [2], [0, 5]], [[3, 6, 7], [1, 4], [2], [5], [0]], [[7], [6], [3], [4], [1, 2, 5], [0]], [[7], [6], [3, 4, 5], [2], [1], [0]]], [[[3], [1], [2, 6], [4], [0], [5, 7]], [[3], [1, 6], [2], [4], [0, 7], [5]], [[3, 6], [1, 2, 4, 7], [0, 5]], [[6], [3, 7], [4], [2], [1, 5], [0]], [[6, 7], [3], [4], [2, 5], [1], [0]], [[7], [6], [3, 4, 5], [2], [1], [0]]]]

def out86 : List Schedule := []

def out87 : List Schedule := []

def out89 : List Schedule := []

private theorem checkedBatch85 :
    (decide (fastSearch 4 10 [3, 1, 2, 6, 4, 0, 5, 7] = out85) = true) ∧
    (decide (fastSearch 4 10 [3, 2, 1, 0, 4, 6, 7, 5] = out86) = true) ∧
    (decide (fastSearch 4 10 [3, 2, 1, 6, 4, 0, 7, 5] = out87) = true) ∧
    (decide (fastNext 4 [3, 1, 2, 0, 4, 6, 5, 7] = [[[3], [1], [2], [0, 4, 6], [5], [7]],
      [[3], [1, 2], [0], [4], [6], [5, 7]],
      [[3], [1, 2], [0, 4, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 4 10 [3, 1, 6, 0, 4, 2, 5, 7] = out89) = true) := by decide +kernel

theorem checked85 : fastSearch 4 10 [3, 1, 2, 6, 4, 0, 5, 7] = out85 :=
  of_decide_eq_true checkedBatch85.1

theorem checked86 : fastSearch 4 10 [3, 2, 1, 0, 4, 6, 7, 5] = out86 :=
  of_decide_eq_true checkedBatch85.2.1

theorem checked87 : fastSearch 4 10 [3, 2, 1, 6, 4, 0, 7, 5] = out87 :=
  of_decide_eq_true checkedBatch85.2.2.1

theorem next88 : fastNext 4 [3, 1, 2, 0, 4, 6, 5, 7] = [[[3], [1], [2], [0, 4, 6], [5], [7]], [[3], [1, 2], [0], [4], [6], [5, 7]], [[3], [1, 2], [0, 4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch85.2.2.2.1

theorem checked89 : fastSearch 4 10 [3, 1, 6, 0, 4, 2, 5, 7] = out89 :=
  of_decide_eq_true checkedBatch85.2.2.2.2

def out90 : List Schedule := []

def out91 : List Schedule := []

def out92 : List Schedule := []

def out93 : List Schedule := []

def out94 : List Schedule := []

private theorem checkedBatch90 :
    (decide (fastSearch 4 10 [3, 1, 0, 6, 4, 5, 2, 7] = out90) = true) ∧
    (decide (fastSearch 4 9 [6, 3, 1, 0, 4, 5, 2, 7] = out91) = true) ∧
    (decide (fastSearch 4 9 [6, 3, 1, 4, 0, 5, 2, 7] = out92) = true) ∧
    (decide (fastSearch 4 9 [6, 3, 1, 0, 5, 4, 2, 7] = out93) = true) ∧
    (decide (fastSearch 4 9 [1, 3, 6, 5, 4, 0, 2, 7] = out94) = true) := by decide +kernel

theorem checked90 : fastSearch 4 10 [3, 1, 0, 6, 4, 5, 2, 7] = out90 :=
  of_decide_eq_true checkedBatch90.1

theorem checked91 : fastSearch 4 9 [6, 3, 1, 0, 4, 5, 2, 7] = out91 :=
  of_decide_eq_true checkedBatch90.2.1

theorem checked92 : fastSearch 4 9 [6, 3, 1, 4, 0, 5, 2, 7] = out92 :=
  of_decide_eq_true checkedBatch90.2.2.1

theorem checked93 : fastSearch 4 9 [6, 3, 1, 0, 5, 4, 2, 7] = out93 :=
  of_decide_eq_true checkedBatch90.2.2.2.1

theorem checked94 : fastSearch 4 9 [1, 3, 6, 5, 4, 0, 2, 7] = out94 :=
  of_decide_eq_true checkedBatch90.2.2.2.2

def out95 : List Schedule := []

def out96 : List Schedule := []

def out97 : List Schedule := []

def out98 : List Schedule := []

def out99 : List Schedule := []

private theorem checkedBatch95 :
    (decide (fastSearch 4 9 [6, 3, 1, 5, 4, 0, 2, 7] = out95) = true) ∧
    (decide (fastSearch 4 9 [3, 1, 6, 0, 4, 5, 7, 2] = out96) = true) ∧
    (decide (fastSearch 4 9 [1, 6, 3, 0, 4, 5, 7, 2] = out97) = true) ∧
    (decide (fastSearch 4 9 [3, 1, 6, 5, 4, 0, 7, 2] = out98) = true) ∧
    (decide (fastSearch 4 9 [1, 6, 3, 5, 4, 0, 7, 2] = out99) = true) := by decide +kernel

theorem checked95 : fastSearch 4 9 [6, 3, 1, 5, 4, 0, 2, 7] = out95 :=
  of_decide_eq_true checkedBatch95.1

theorem checked96 : fastSearch 4 9 [3, 1, 6, 0, 4, 5, 7, 2] = out96 :=
  of_decide_eq_true checkedBatch95.2.1

theorem checked97 : fastSearch 4 9 [1, 6, 3, 0, 4, 5, 7, 2] = out97 :=
  of_decide_eq_true checkedBatch95.2.2.1

theorem checked98 : fastSearch 4 9 [3, 1, 6, 5, 4, 0, 7, 2] = out98 :=
  of_decide_eq_true checkedBatch95.2.2.2.1

theorem checked99 : fastSearch 4 9 [1, 6, 3, 5, 4, 0, 7, 2] = out99 :=
  of_decide_eq_true checkedBatch95.2.2.2.2

end MarkedDeterminantCoverage4
