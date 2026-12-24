/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction4
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction4.checked80
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out80 : List Schedule := []

def out81 : List Schedule := []

def out82 : List Schedule := []

def out83 : List Schedule := []

def out84 : List Schedule := []

private theorem checkedBatch80 :
    (decide (fastSearch 0 9 [0, 4, 2, 5, 6, 7, 1, 3] = out80) = true) ∧
    (decide (fastSearch 0 9 [0, 2, 5, 4, 6, 7, 1, 3] = out81) = true) ∧
    (decide (fastSearch 0 9 [5, 4, 2, 0, 6, 7, 1, 3] = out82) = true) ∧
    (decide (fastSearch 0 9 [0, 2, 4, 6, 5, 7, 1, 3] = out83) = true) ∧
    (decide (fastSearch 0 9 [4, 2, 0, 6, 5, 7, 1, 3] = out84) = true) := by decide +kernel

theorem checked80 : fastSearch 0 9 [0, 4, 2, 5, 6, 7, 1, 3] = out80 :=
  of_decide_eq_true checkedBatch80.1

theorem checked81 : fastSearch 0 9 [0, 2, 5, 4, 6, 7, 1, 3] = out81 :=
  of_decide_eq_true checkedBatch80.2.1

theorem checked82 : fastSearch 0 9 [5, 4, 2, 0, 6, 7, 1, 3] = out82 :=
  of_decide_eq_true checkedBatch80.2.2.1

theorem checked83 : fastSearch 0 9 [0, 2, 4, 6, 5, 7, 1, 3] = out83 :=
  of_decide_eq_true checkedBatch80.2.2.2.1

theorem checked84 : fastSearch 0 9 [4, 2, 0, 6, 5, 7, 1, 3] = out84 :=
  of_decide_eq_true checkedBatch80.2.2.2.2

def out85 : List Schedule := []

def out87 : List Schedule := []

def out88 : List Schedule := []

def out89 : List Schedule := []

private theorem checkedBatch85 :
    (decide (fastSearch 0 9 [6, 5, 4, 2, 0, 7, 1, 3] = out85) = true) ∧
    (decide (fastNext 0 [0, 2, 4, 5, 6, 1, 7, 3] = [[[0], [2, 4, 5], [6], [1], [7], [3]],
      [[0], [2, 4], [5, 6], [1], [7], [3]],
      [[0], [2], [4, 5, 6], [1], [7], [3]],
      [[0, 2], [4, 5, 6], [1], [7], [3]],
      [[0, 2, 4, 5, 6], [1], [7], [3]],
      [[0], [2, 4], [5], [6], [1, 7], [3]],
      [[0], [2], [4, 5], [6], [1, 7], [3]],
      [[0, 2, 4, 5], [6], [1, 7], [3]],
      [[0], [2], [4], [5, 6], [1, 7], [3]],
      [[0, 2, 4], [5, 6], [1, 7], [3]],
      [[0, 2, 4, 5, 6], [1, 7], [3]]]) = true) ∧
    (decide (fastSearch 0 10 [4, 2, 0, 5, 6, 1, 7, 3] = out87) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 5, 4, 6, 1, 7, 3] = out88) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 4, 2, 6, 1, 7, 3] = out89) = true) := by decide +kernel

theorem checked85 : fastSearch 0 9 [6, 5, 4, 2, 0, 7, 1, 3] = out85 :=
  of_decide_eq_true checkedBatch85.1

theorem next86 : fastNext 0 [0, 2, 4, 5, 6, 1, 7, 3] = [[[0], [2, 4, 5], [6], [1], [7], [3]], [[0], [2, 4], [5, 6], [1], [7], [3]], [[0], [2], [4, 5, 6], [1], [7], [3]], [[0, 2], [4, 5, 6], [1], [7], [3]], [[0, 2, 4, 5, 6], [1], [7], [3]], [[0], [2, 4], [5], [6], [1, 7], [3]], [[0], [2], [4, 5], [6], [1, 7], [3]], [[0, 2, 4, 5], [6], [1, 7], [3]], [[0], [2], [4], [5, 6], [1, 7], [3]], [[0, 2, 4], [5, 6], [1, 7], [3]], [[0, 2, 4, 5, 6], [1, 7], [3]]] :=
  of_decide_eq_true checkedBatch85.2.1

theorem checked87 : fastSearch 0 10 [4, 2, 0, 5, 6, 1, 7, 3] = out87 :=
  of_decide_eq_true checkedBatch85.2.2.1

theorem checked88 : fastSearch 0 10 [2, 0, 5, 4, 6, 1, 7, 3] = out88 :=
  of_decide_eq_true checkedBatch85.2.2.2.1

theorem checked89 : fastSearch 0 10 [0, 5, 4, 2, 6, 1, 7, 3] = out89 :=
  of_decide_eq_true checkedBatch85.2.2.2.2

def out90 : List Schedule := []

def out92 : List Schedule := []

def out93 : List Schedule := []

def out94 : List Schedule := []

private theorem checkedBatch90 :
    (decide (fastSearch 0 10 [5, 4, 2, 0, 6, 1, 7, 3] = out90) = true) ∧
    (decide (fastNext 0 [0, 2, 4, 5, 1, 6, 3, 7] = [[[0], [2, 4, 5], [1], [6], [3], [7]],
      [[0], [2, 4], [5], [1, 6], [3], [7]],
      [[0], [2], [4, 5], [1, 6], [3], [7]],
      [[0, 2, 4, 5], [1, 6], [3], [7]],
      [[0], [2, 4], [5], [1], [6], [3, 7]],
      [[0], [2], [4, 5], [1], [6], [3, 7]],
      [[0, 2, 4, 5], [1], [6], [3, 7]],
      [[0], [2], [4], [5], [1, 6], [3, 7]],
      [[0, 2, 4], [5], [1, 6], [3, 7]],
      [[0, 2], [4, 5], [1, 6], [3, 7]],
      [[0], [2, 4, 5], [1, 6], [3, 7]],
      [[0, 2, 4, 5], [1, 6], [3, 7]]]) = true) ∧
    (decide (fastSearch 0 11 [4, 2, 0, 5, 1, 6, 3, 7] = out92) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 2, 1, 5, 3, 7, 6] = out93) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 4, 2, 1, 3, 7, 6] = out94) = true) := by decide +kernel

theorem checked90 : fastSearch 0 10 [5, 4, 2, 0, 6, 1, 7, 3] = out90 :=
  of_decide_eq_true checkedBatch90.1

theorem next91 : fastNext 0 [0, 2, 4, 5, 1, 6, 3, 7] = [[[0], [2, 4, 5], [1], [6], [3], [7]], [[0], [2, 4], [5], [1, 6], [3], [7]], [[0], [2], [4, 5], [1, 6], [3], [7]], [[0, 2, 4, 5], [1, 6], [3], [7]], [[0], [2, 4], [5], [1], [6], [3, 7]], [[0], [2], [4, 5], [1], [6], [3, 7]], [[0, 2, 4, 5], [1], [6], [3, 7]], [[0], [2], [4], [5], [1, 6], [3, 7]], [[0, 2, 4], [5], [1, 6], [3, 7]], [[0, 2], [4, 5], [1, 6], [3, 7]], [[0], [2, 4, 5], [1, 6], [3, 7]], [[0, 2, 4, 5], [1, 6], [3, 7]]] :=
  of_decide_eq_true checkedBatch90.2.1

theorem checked92 : fastSearch 0 11 [4, 2, 0, 5, 1, 6, 3, 7] = out92 :=
  of_decide_eq_true checkedBatch90.2.2.1

theorem checked93 : fastSearch 0 11 [0, 4, 2, 1, 5, 3, 7, 6] = out93 :=
  of_decide_eq_true checkedBatch90.2.2.2.1

theorem checked94 : fastSearch 0 10 [0, 5, 4, 2, 1, 3, 7, 6] = out94 :=
  of_decide_eq_true checkedBatch90.2.2.2.2

def out95 : List Schedule := []

def out96 : List Schedule := []

def out97 : List Schedule := []

def out98 : List Schedule := []

def out99 : List Schedule := []

private theorem checkedBatch95 :
    (decide (fastSearch 0 10 [0, 2, 5, 4, 3, 1, 7, 6] = out95) = true) ∧
    (decide (fastSearch 0 10 [5, 4, 2, 0, 3, 1, 7, 6] = out96) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 2, 5, 1, 7, 3, 6] = out97) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 5, 4, 1, 7, 3, 6] = out98) = true) ∧
    (decide (fastSearch 0 10 [5, 4, 2, 0, 1, 7, 3, 6] = out99) = true) := by decide +kernel

theorem checked95 : fastSearch 0 10 [0, 2, 5, 4, 3, 1, 7, 6] = out95 :=
  of_decide_eq_true checkedBatch95.1

theorem checked96 : fastSearch 0 10 [5, 4, 2, 0, 3, 1, 7, 6] = out96 :=
  of_decide_eq_true checkedBatch95.2.1

theorem checked97 : fastSearch 0 10 [0, 4, 2, 5, 1, 7, 3, 6] = out97 :=
  of_decide_eq_true checkedBatch95.2.2.1

theorem checked98 : fastSearch 0 10 [0, 2, 5, 4, 1, 7, 3, 6] = out98 :=
  of_decide_eq_true checkedBatch95.2.2.2.1

theorem checked99 : fastSearch 0 10 [5, 4, 2, 0, 1, 7, 3, 6] = out99 :=
  of_decide_eq_true checkedBatch95.2.2.2.2

end MarkedDeterminantCoverage0
