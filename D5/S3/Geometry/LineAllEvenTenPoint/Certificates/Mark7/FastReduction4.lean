/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction4
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction4.checked80
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out80 : List Schedule := []

def out81 : List Schedule := []

def out82 : List Schedule := []

def out83 : List Schedule := []

def out84 : List Schedule := []

private theorem checkedBatch80 :
    (decide (fastSearch 7 10 [1, 4, 3, 5, 0, 2, 6, 7] = out80) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 3, 0, 5, 6, 2, 7] = out81) = true) ∧
    (decide (fastSearch 7 9 [4, 3, 1, 5, 0, 6, 2, 7] = out82) = true) ∧
    (decide (fastSearch 7 9 [1, 5, 4, 3, 0, 6, 2, 7] = out83) = true) ∧
    (decide (fastSearch 7 9 [3, 1, 4, 5, 6, 0, 2, 7] = out84) = true) := by decide +kernel

theorem checked80 : fastSearch 7 10 [1, 4, 3, 5, 0, 2, 6, 7] = out80 :=
  of_decide_eq_true checkedBatch80.1

theorem checked81 : fastSearch 7 10 [1, 4, 3, 0, 5, 6, 2, 7] = out81 :=
  of_decide_eq_true checkedBatch80.2.1

theorem checked82 : fastSearch 7 9 [4, 3, 1, 5, 0, 6, 2, 7] = out82 :=
  of_decide_eq_true checkedBatch80.2.2.1

theorem checked83 : fastSearch 7 9 [1, 5, 4, 3, 0, 6, 2, 7] = out83 :=
  of_decide_eq_true checkedBatch80.2.2.2.1

theorem checked84 : fastSearch 7 9 [3, 1, 4, 5, 6, 0, 2, 7] = out84 :=
  of_decide_eq_true checkedBatch80.2.2.2.2

def out85 : List Schedule := []

def out86 : List Schedule := []

def out87 : List Schedule := []

def out88 : List Schedule := []

def out89 : List Schedule := []

private theorem checkedBatch85 :
    (decide (fastSearch 7 9 [1, 4, 3, 5, 6, 0, 2, 7] = out85) = true) ∧
    (decide (fastSearch 7 9 [1, 3, 5, 4, 6, 0, 2, 7] = out86) = true) ∧
    (decide (fastSearch 7 9 [4, 3, 1, 5, 0, 6, 7, 2] = out87) = true) ∧
    (decide (fastSearch 7 9 [1, 5, 4, 3, 0, 6, 7, 2] = out88) = true) ∧
    (decide (fastSearch 7 9 [5, 4, 3, 1, 0, 6, 7, 2] = out89) = true) := by decide +kernel

theorem checked85 : fastSearch 7 9 [1, 4, 3, 5, 6, 0, 2, 7] = out85 :=
  of_decide_eq_true checkedBatch85.1

theorem checked86 : fastSearch 7 9 [1, 3, 5, 4, 6, 0, 2, 7] = out86 :=
  of_decide_eq_true checkedBatch85.2.1

theorem checked87 : fastSearch 7 9 [4, 3, 1, 5, 0, 6, 7, 2] = out87 :=
  of_decide_eq_true checkedBatch85.2.2.1

theorem checked88 : fastSearch 7 9 [1, 5, 4, 3, 0, 6, 7, 2] = out88 :=
  of_decide_eq_true checkedBatch85.2.2.2.1

theorem checked89 : fastSearch 7 9 [5, 4, 3, 1, 0, 6, 7, 2] = out89 :=
  of_decide_eq_true checkedBatch85.2.2.2.2

def out90 : List Schedule := []

def out91 : List Schedule := []

def out93 : List Schedule := []

def out94 : List Schedule := []

private theorem checkedBatch90 :
    (decide (fastSearch 7 9 [3, 1, 5, 4, 6, 0, 7, 2] = out90) = true) ∧
    (decide (fastSearch 7 9 [5, 4, 3, 1, 6, 0, 7, 2] = out91) = true) ∧
    (decide (fastNext 7 [1, 3, 4, 5, 0, 6, 2, 7] = [[[1, 3, 4], [5], [0], [6], [2], [7]],
      [[1, 3], [4, 5], [0], [6], [2], [7]],
      [[1], [3, 4, 5], [0], [6], [2], [7]],
      [[1, 3], [4], [5], [0, 6], [2], [7]],
      [[1], [3, 4], [5], [0, 6], [2], [7]],
      [[1], [3], [4, 5], [0, 6], [2], [7]],
      [[1, 3, 4], [5], [0], [6], [2, 7]],
      [[1], [3, 4, 5], [0], [6], [2, 7]],
      [[1, 3, 4, 5], [0], [6], [2, 7]],
      [[1, 3], [4, 5], [0, 6], [2, 7]],
      [[1, 3, 4, 5], [0, 6], [2, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [4, 3, 1, 5, 0, 6, 2, 7] = out93) = true) ∧
    (decide (fastSearch 7 10 [4, 3, 1, 0, 5, 2, 7, 6] = out94) = true) := by decide +kernel

theorem checked90 : fastSearch 7 9 [3, 1, 5, 4, 6, 0, 7, 2] = out90 :=
  of_decide_eq_true checkedBatch90.1

theorem checked91 : fastSearch 7 9 [5, 4, 3, 1, 6, 0, 7, 2] = out91 :=
  of_decide_eq_true checkedBatch90.2.1

theorem next92 : fastNext 7 [1, 3, 4, 5, 0, 6, 2, 7] = [[[1, 3, 4], [5], [0], [6], [2], [7]], [[1, 3], [4, 5], [0], [6], [2], [7]], [[1], [3, 4, 5], [0], [6], [2], [7]], [[1, 3], [4], [5], [0, 6], [2], [7]], [[1], [3, 4], [5], [0, 6], [2], [7]], [[1], [3], [4, 5], [0, 6], [2], [7]], [[1, 3, 4], [5], [0], [6], [2, 7]], [[1], [3, 4, 5], [0], [6], [2, 7]], [[1, 3, 4, 5], [0], [6], [2, 7]], [[1, 3], [4, 5], [0, 6], [2, 7]], [[1, 3, 4, 5], [0, 6], [2, 7]]] :=
  of_decide_eq_true checkedBatch90.2.2.1

theorem checked93 : fastSearch 7 10 [4, 3, 1, 5, 0, 6, 2, 7] = out93 :=
  of_decide_eq_true checkedBatch90.2.2.2.1

theorem checked94 : fastSearch 7 10 [4, 3, 1, 0, 5, 2, 7, 6] = out94 :=
  of_decide_eq_true checkedBatch90.2.2.2.2

def out95 : List Schedule := []

def out96 : List Schedule := []

def out97 : List Schedule := []

def out98 : List Schedule := []

private theorem checkedBatch95 :
    (decide (fastSearch 7 10 [4, 3, 1, 0, 5, 7, 6, 2] = out95) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 4, 5, 0, 7, 6, 2] = out96) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 3, 5, 0, 7, 6, 2] = out97) = true) ∧
    (decide (fastSearch 7 10 [4, 3, 1, 5, 0, 7, 6, 2] = out98) = true) ∧
    (decide (fastNext 7 [1, 3, 4, 0, 5, 2, 6, 7] = [[[1, 3, 4], [0], [5], [2], [6], [7]],
      [[1, 3], [4], [0, 5], [2], [6], [7]],
      [[1], [3, 4], [0, 5], [2], [6], [7]],
      [[1, 3], [4], [0], [5], [2, 6], [7]],
      [[1], [3, 4], [0], [5], [2, 6], [7]],
      [[1], [3], [4], [0, 5], [2, 6], [7]],
      [[1, 3, 4], [0, 5], [2, 6], [7]],
      [[1, 3, 4], [0], [5], [2], [6, 7]],
      [[1, 3, 4], [0], [5], [2, 6, 7]],
      [[1, 3], [4], [0, 5], [2, 6, 7]],
      [[1], [3, 4], [0, 5], [2, 6, 7]],
      [[1, 3, 4], [0, 5], [2, 6, 7]]]) = true) := by decide +kernel

theorem checked95 : fastSearch 7 10 [4, 3, 1, 0, 5, 7, 6, 2] = out95 :=
  of_decide_eq_true checkedBatch95.1

theorem checked96 : fastSearch 7 10 [3, 1, 4, 5, 0, 7, 6, 2] = out96 :=
  of_decide_eq_true checkedBatch95.2.1

theorem checked97 : fastSearch 7 10 [1, 4, 3, 5, 0, 7, 6, 2] = out97 :=
  of_decide_eq_true checkedBatch95.2.2.1

theorem checked98 : fastSearch 7 10 [4, 3, 1, 5, 0, 7, 6, 2] = out98 :=
  of_decide_eq_true checkedBatch95.2.2.2.1

theorem next99 : fastNext 7 [1, 3, 4, 0, 5, 2, 6, 7] = [[[1, 3, 4], [0], [5], [2], [6], [7]], [[1, 3], [4], [0, 5], [2], [6], [7]], [[1], [3, 4], [0, 5], [2], [6], [7]], [[1, 3], [4], [0], [5], [2, 6], [7]], [[1], [3, 4], [0], [5], [2, 6], [7]], [[1], [3], [4], [0, 5], [2, 6], [7]], [[1, 3, 4], [0, 5], [2, 6], [7]], [[1, 3, 4], [0], [5], [2], [6, 7]], [[1, 3, 4], [0], [5], [2, 6, 7]], [[1, 3], [4], [0, 5], [2, 6, 7]], [[1], [3, 4], [0, 5], [2, 6, 7]], [[1, 3, 4], [0, 5], [2, 6, 7]]] :=
  of_decide_eq_true checkedBatch95.2.2.2.2

end MarkedDeterminantCoverage7
