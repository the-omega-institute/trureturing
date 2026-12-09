/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction4
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction4.checked80
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out80 : List Schedule := []

def out81 : List Schedule := []

def out82 : List Schedule := []

def out83 : List Schedule := []

def out84 : List Schedule := []

private theorem checkedBatch80 :
    (decide (fastSearch 1 10 [0, 1, 5, 6, 3, 2, 7, 4] = out80) = true) ∧
    (decide (fastSearch 1 10 [5, 1, 0, 6, 3, 2, 7, 4] = out81) = true) ∧
    (decide (fastSearch 1 10 [0, 1, 5, 3, 6, 7, 4, 2] = out82) = true) ∧
    (decide (fastSearch 1 10 [1, 0, 5, 3, 6, 7, 4, 2] = out83) = true) ∧
    (decide (fastSearch 1 10 [0, 5, 1, 3, 6, 7, 4, 2] = out84) = true) := by decide +kernel

theorem checked80 : fastSearch 1 10 [0, 1, 5, 6, 3, 2, 7, 4] = out80 :=
  of_decide_eq_true checkedBatch80.1

theorem checked81 : fastSearch 1 10 [5, 1, 0, 6, 3, 2, 7, 4] = out81 :=
  of_decide_eq_true checkedBatch80.2.1

theorem checked82 : fastSearch 1 10 [0, 1, 5, 3, 6, 7, 4, 2] = out82 :=
  of_decide_eq_true checkedBatch80.2.2.1

theorem checked83 : fastSearch 1 10 [1, 0, 5, 3, 6, 7, 4, 2] = out83 :=
  of_decide_eq_true checkedBatch80.2.2.2.1

theorem checked84 : fastSearch 1 10 [0, 5, 1, 3, 6, 7, 4, 2] = out84 :=
  of_decide_eq_true checkedBatch80.2.2.2.2

def out85 : List Schedule := []

def out86 : List Schedule := []

def out88 : List Schedule := []

def out89 : List Schedule := []

private theorem checkedBatch85 :
    (decide (fastSearch 1 10 [5, 1, 0, 3, 6, 7, 4, 2] = out85) = true) ∧
    (decide (fastSearch 1 10 [5, 1, 0, 6, 3, 7, 4, 2] = out86) = true) ∧
    (decide (fastNext 1 [0, 1, 5, 3, 6, 2, 4, 7] = [[[0, 1, 5], [3], [6], [2], [4], [7]],
      [[0], [1], [5], [3, 6], [2, 4], [7]],
      [[0, 1, 5], [3, 6], [2, 4], [7]],
      [[0], [1], [5], [3, 6], [2], [4, 7]],
      [[0, 1, 5], [3, 6], [2], [4, 7]],
      [[0], [1], [5], [3], [6], [2, 4, 7]],
      [[0, 1], [5], [3], [6], [2, 4, 7]],
      [[0], [1, 5], [3], [6], [2, 4, 7]],
      [[0, 1, 5], [3], [6], [2, 4, 7]],
      [[0, 1, 5], [3, 6], [2, 4, 7]]]) = true) ∧
    (decide (fastSearch 1 11 [5, 3, 1, 0, 6, 2, 4, 7] = out88) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 5, 3, 2, 6, 7, 4] = out89) = true) := by decide +kernel

theorem checked85 : fastSearch 1 10 [5, 1, 0, 3, 6, 7, 4, 2] = out85 :=
  of_decide_eq_true checkedBatch85.1

theorem checked86 : fastSearch 1 10 [5, 1, 0, 6, 3, 7, 4, 2] = out86 :=
  of_decide_eq_true checkedBatch85.2.1

theorem next87 : fastNext 1 [0, 1, 5, 3, 6, 2, 4, 7] = [[[0, 1, 5], [3], [6], [2], [4], [7]], [[0], [1], [5], [3, 6], [2, 4], [7]], [[0, 1, 5], [3, 6], [2, 4], [7]], [[0], [1], [5], [3, 6], [2], [4, 7]], [[0, 1, 5], [3, 6], [2], [4, 7]], [[0], [1], [5], [3], [6], [2, 4, 7]], [[0, 1], [5], [3], [6], [2, 4, 7]], [[0], [1, 5], [3], [6], [2, 4, 7]], [[0, 1, 5], [3], [6], [2, 4, 7]], [[0, 1, 5], [3, 6], [2, 4, 7]]] :=
  of_decide_eq_true checkedBatch85.2.2.1

theorem checked88 : fastSearch 1 11 [5, 3, 1, 0, 6, 2, 4, 7] = out88 :=
  of_decide_eq_true checkedBatch85.2.2.2.1

theorem checked89 : fastSearch 1 11 [0, 1, 5, 3, 2, 6, 7, 4] = out89 :=
  of_decide_eq_true checkedBatch85.2.2.2.2

def out90 : List Schedule := []

def out91 : List Schedule := []

def out92 : List Schedule := []

def out93 : List Schedule := []

def out94 : List Schedule := []

private theorem checkedBatch90 :
    (decide (fastSearch 1 11 [5, 3, 1, 0, 2, 6, 7, 4] = out90) = true) ∧
    (decide (fastSearch 1 10 [3, 1, 0, 5, 6, 2, 7, 4] = out91) = true) ∧
    (decide (fastSearch 1 10 [0, 1, 6, 5, 3, 2, 7, 4] = out92) = true) ∧
    (decide (fastSearch 1 10 [1, 0, 6, 5, 3, 2, 7, 4] = out93) = true) ∧
    (decide (fastSearch 1 10 [6, 5, 3, 1, 0, 2, 7, 4] = out94) = true) := by decide +kernel

theorem checked90 : fastSearch 1 11 [5, 3, 1, 0, 2, 6, 7, 4] = out90 :=
  of_decide_eq_true checkedBatch90.1

theorem checked91 : fastSearch 1 10 [3, 1, 0, 5, 6, 2, 7, 4] = out91 :=
  of_decide_eq_true checkedBatch90.2.1

theorem checked92 : fastSearch 1 10 [0, 1, 6, 5, 3, 2, 7, 4] = out92 :=
  of_decide_eq_true checkedBatch90.2.2.1

theorem checked93 : fastSearch 1 10 [1, 0, 6, 5, 3, 2, 7, 4] = out93 :=
  of_decide_eq_true checkedBatch90.2.2.2.1

theorem checked94 : fastSearch 1 10 [6, 5, 3, 1, 0, 2, 7, 4] = out94 :=
  of_decide_eq_true checkedBatch90.2.2.2.2

def out95 : List Schedule := []

def out96 : List Schedule := []

def out97 : List Schedule := []

def out98 : List Schedule := []

def out99 : List Schedule := []

private theorem checkedBatch95 :
    (decide (fastSearch 1 10 [0, 1, 5, 3, 6, 7, 2, 4] = out95) = true) ∧
    (decide (fastSearch 1 10 [5, 3, 1, 0, 6, 7, 2, 4] = out96) = true) ∧
    (decide (fastSearch 1 10 [0, 1, 3, 6, 5, 7, 2, 4] = out97) = true) ∧
    (decide (fastSearch 1 10 [3, 1, 0, 6, 5, 7, 2, 4] = out98) = true) ∧
    (decide (fastSearch 1 10 [0, 6, 5, 3, 1, 7, 2, 4] = out99) = true) := by decide +kernel

theorem checked95 : fastSearch 1 10 [0, 1, 5, 3, 6, 7, 2, 4] = out95 :=
  of_decide_eq_true checkedBatch95.1

theorem checked96 : fastSearch 1 10 [5, 3, 1, 0, 6, 7, 2, 4] = out96 :=
  of_decide_eq_true checkedBatch95.2.1

theorem checked97 : fastSearch 1 10 [0, 1, 3, 6, 5, 7, 2, 4] = out97 :=
  of_decide_eq_true checkedBatch95.2.2.1

theorem checked98 : fastSearch 1 10 [3, 1, 0, 6, 5, 7, 2, 4] = out98 :=
  of_decide_eq_true checkedBatch95.2.2.2.1

theorem checked99 : fastSearch 1 10 [0, 6, 5, 3, 1, 7, 2, 4] = out99 :=
  of_decide_eq_true checkedBatch95.2.2.2.2

end MarkedDeterminantCoverage1
