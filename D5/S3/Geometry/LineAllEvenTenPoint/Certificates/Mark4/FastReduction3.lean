/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction3
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction3.checked60
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out60 : List Schedule := []

def out61 : List Schedule := []

def out62 : List Schedule := [[[[1, 7], [5], [3], [4], [0], [2, 6]], [[7], [1, 5], [3], [4], [0, 6], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

def out63 : List Schedule := []

def out64 : List Schedule := []

private theorem checkedBatch60 :
    (decide (fastSearch 4 8 [5, 3, 1, 7, 4, 0, 2, 6] = out60) = true) ∧
    (decide (fastSearch 4 8 [3, 1, 7, 5, 4, 0, 2, 6] = out61) = true) ∧
    (decide (fastSearch 4 8 [1, 7, 5, 3, 4, 0, 2, 6] = out62) = true) ∧
    (decide (fastSearch 4 8 [3, 1, 5, 7, 4, 2, 0, 6] = out63) = true) ∧
    (decide (fastSearch 4 8 [1, 5, 3, 7, 4, 2, 0, 6] = out64) = true) := by decide +kernel

theorem checked60 : fastSearch 4 8 [5, 3, 1, 7, 4, 0, 2, 6] = out60 :=
  of_decide_eq_true checkedBatch60.1

theorem checked61 : fastSearch 4 8 [3, 1, 7, 5, 4, 0, 2, 6] = out61 :=
  of_decide_eq_true checkedBatch60.2.1

theorem checked62 : fastSearch 4 8 [1, 7, 5, 3, 4, 0, 2, 6] = out62 :=
  of_decide_eq_true checkedBatch60.2.2.1

theorem checked63 : fastSearch 4 8 [3, 1, 5, 7, 4, 2, 0, 6] = out63 :=
  of_decide_eq_true checkedBatch60.2.2.2.1

theorem checked64 : fastSearch 4 8 [1, 5, 3, 7, 4, 2, 0, 6] = out64 :=
  of_decide_eq_true checkedBatch60.2.2.2.2

def out65 : List Schedule := []

def out66 : List Schedule := []

def out67 : List Schedule := [[[[1, 5], [3, 7], [4], [0], [6], [2]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [5], [3, 7], [4], [0, 6], [2]], [[1, 5, 7], [3], [4], [6], [0], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

def out68 : List Schedule := []

def out69 : List Schedule := []

private theorem checkedBatch65 :
    (decide (fastSearch 4 8 [1, 3, 7, 5, 4, 2, 0, 6] = out65) = true) ∧
    (decide (fastSearch 4 8 [3, 1, 5, 7, 4, 0, 6, 2] = out66) = true) ∧
    (decide (fastSearch 4 8 [1, 5, 3, 7, 4, 0, 6, 2] = out67) = true) ∧
    (decide (fastSearch 4 8 [1, 3, 7, 5, 4, 0, 6, 2] = out68) = true) ∧
    (decide (fastSearch 4 8 [1, 3, 5, 7, 4, 6, 2, 0] = out69) = true) := by decide +kernel

theorem checked65 : fastSearch 4 8 [1, 3, 7, 5, 4, 2, 0, 6] = out65 :=
  of_decide_eq_true checkedBatch65.1

theorem checked66 : fastSearch 4 8 [3, 1, 5, 7, 4, 0, 6, 2] = out66 :=
  of_decide_eq_true checkedBatch65.2.1

theorem checked67 : fastSearch 4 8 [1, 5, 3, 7, 4, 0, 6, 2] = out67 :=
  of_decide_eq_true checkedBatch65.2.2.1

theorem checked68 : fastSearch 4 8 [1, 3, 7, 5, 4, 0, 6, 2] = out68 :=
  of_decide_eq_true checkedBatch65.2.2.2.1

theorem checked69 : fastSearch 4 8 [1, 3, 5, 7, 4, 6, 2, 0] = out69 :=
  of_decide_eq_true checkedBatch65.2.2.2.2

def out70 : List Schedule := []

def out71 : List Schedule := []

def out72 : List Schedule := []

def out73 : List Schedule := []

private theorem checkedBatch70 :
    (decide (fastSearch 4 8 [5, 3, 1, 7, 4, 6, 2, 0] = out70) = true) ∧
    (decide (fastSearch 4 8 [3, 1, 7, 5, 4, 6, 2, 0] = out71) = true) ∧
    (decide (fastSearch 4 8 [1, 7, 5, 3, 4, 6, 2, 0] = out72) = true) ∧
    (decide (fastSearch 4 8 [7, 5, 3, 1, 4, 6, 2, 0] = out73) = true) ∧
    (decide (fastNext 4 [1, 3, 5, 7, 4, 0, 2, 6] = [[[1, 3, 5], [7], [4], [0], [2], [6]],
      [[1, 3], [5, 7], [4], [0], [2], [6]],
      [[1], [3, 5, 7], [4], [0], [2], [6]],
      [[1, 3], [5], [7], [4], [0, 2], [6]],
      [[1], [3, 5], [7], [4], [0, 2], [6]],
      [[1], [3], [5, 7], [4], [0, 2], [6]],
      [[1, 3], [5], [7], [4], [0], [2, 6]],
      [[1], [3, 5], [7], [4], [0], [2, 6]],
      [[1], [3], [5, 7], [4], [0], [2, 6]],
      [[1], [3], [5], [7], [4], [0, 2, 6]],
      [[1, 3, 5], [7], [4], [0, 2, 6]],
      [[1, 3], [5, 7], [4], [0, 2, 6]],
      [[1], [3, 5, 7], [4], [0, 2, 6]],
      [[1, 3, 5, 7], [4], [0, 2, 6]]]) = true) := by decide +kernel

theorem checked70 : fastSearch 4 8 [5, 3, 1, 7, 4, 6, 2, 0] = out70 :=
  of_decide_eq_true checkedBatch70.1

theorem checked71 : fastSearch 4 8 [3, 1, 7, 5, 4, 6, 2, 0] = out71 :=
  of_decide_eq_true checkedBatch70.2.1

theorem checked72 : fastSearch 4 8 [1, 7, 5, 3, 4, 6, 2, 0] = out72 :=
  of_decide_eq_true checkedBatch70.2.2.1

theorem checked73 : fastSearch 4 8 [7, 5, 3, 1, 4, 6, 2, 0] = out73 :=
  of_decide_eq_true checkedBatch70.2.2.2.1

theorem next74 : fastNext 4 [1, 3, 5, 7, 4, 0, 2, 6] = [[[1, 3, 5], [7], [4], [0], [2], [6]], [[1, 3], [5, 7], [4], [0], [2], [6]], [[1], [3, 5, 7], [4], [0], [2], [6]], [[1, 3], [5], [7], [4], [0, 2], [6]], [[1], [3, 5], [7], [4], [0, 2], [6]], [[1], [3], [5, 7], [4], [0, 2], [6]], [[1, 3], [5], [7], [4], [0], [2, 6]], [[1], [3, 5], [7], [4], [0], [2, 6]], [[1], [3], [5, 7], [4], [0], [2, 6]], [[1], [3], [5], [7], [4], [0, 2, 6]], [[1, 3, 5], [7], [4], [0, 2, 6]], [[1, 3], [5, 7], [4], [0, 2, 6]], [[1], [3, 5, 7], [4], [0, 2, 6]], [[1, 3, 5, 7], [4], [0, 2, 6]]] :=
  of_decide_eq_true checkedBatch70.2.2.2.2

def out75 : List Schedule := []

def out76 : List Schedule := []

def out77 : List Schedule := [[[[1, 5], [3, 7], [4], [0], [6], [2]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [5], [3, 7], [4], [0, 6], [2]], [[1, 5, 7], [3], [4], [6], [0], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

def out78 : List Schedule := []

private theorem checkedBatch75 :
    (decide (fastSearch 4 9 [5, 3, 1, 7, 4, 0, 2, 6] = out75) = true) ∧
    (decide (fastSearch 4 9 [3, 1, 5, 7, 4, 0, 6, 2] = out76) = true) ∧
    (decide (fastSearch 4 9 [1, 5, 3, 7, 4, 0, 6, 2] = out77) = true) ∧
    (decide (fastSearch 4 9 [5, 3, 1, 7, 4, 0, 6, 2] = out78) = true) ∧
    (decide (fastNext 4 [1, 3, 5, 0, 4, 7, 2, 6] = [[[1, 3, 5], [0], [4], [7], [2], [6]],
      [[1, 3, 5], [0, 4], [7], [2], [6]],
      [[1, 3, 5], [0], [4, 7], [2], [6]],
      [[1], [3], [5], [0, 4, 7], [2], [6]],
      [[1, 3, 5], [0, 4, 7], [2], [6]],
      [[1, 3], [5], [0], [4], [7], [2, 6]],
      [[1], [3, 5], [0], [4], [7], [2, 6]],
      [[1, 3], [5], [0, 4, 7], [2, 6]],
      [[1], [3, 5], [0, 4, 7], [2, 6]],
      [[1, 3, 5], [0, 4, 7], [2, 6]]]) = true) := by decide +kernel

theorem checked75 : fastSearch 4 9 [5, 3, 1, 7, 4, 0, 2, 6] = out75 :=
  of_decide_eq_true checkedBatch75.1

theorem checked76 : fastSearch 4 9 [3, 1, 5, 7, 4, 0, 6, 2] = out76 :=
  of_decide_eq_true checkedBatch75.2.1

theorem checked77 : fastSearch 4 9 [1, 5, 3, 7, 4, 0, 6, 2] = out77 :=
  of_decide_eq_true checkedBatch75.2.2.1

theorem checked78 : fastSearch 4 9 [5, 3, 1, 7, 4, 0, 6, 2] = out78 :=
  of_decide_eq_true checkedBatch75.2.2.2.1

theorem next79 : fastNext 4 [1, 3, 5, 0, 4, 7, 2, 6] = [[[1, 3, 5], [0], [4], [7], [2], [6]], [[1, 3, 5], [0, 4], [7], [2], [6]], [[1, 3, 5], [0], [4, 7], [2], [6]], [[1], [3], [5], [0, 4, 7], [2], [6]], [[1, 3, 5], [0, 4, 7], [2], [6]], [[1, 3], [5], [0], [4], [7], [2, 6]], [[1], [3, 5], [0], [4], [7], [2, 6]], [[1, 3], [5], [0, 4, 7], [2, 6]], [[1], [3, 5], [0, 4, 7], [2, 6]], [[1, 3, 5], [0, 4, 7], [2, 6]]] :=
  of_decide_eq_true checkedBatch75.2.2.2.2

end MarkedDeterminantCoverage4
