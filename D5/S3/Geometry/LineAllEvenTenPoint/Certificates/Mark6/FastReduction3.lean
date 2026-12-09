/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction3
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction3.checked60
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out60 : List Schedule := []

def out61 : List Schedule := []

def out63 : List Schedule := []

def out64 : List Schedule := []

private theorem checkedBatch60 :
    (decide (fastSearch 6 10 [1, 3, 5, 2, 7, 4, 0, 6] = out60) = true) ∧
    (decide (fastSearch 6 10 [5, 3, 1, 2, 7, 4, 0, 6] = out61) = true) ∧
    (decide (fastNext 6 [1, 3, 5, 2, 0, 4, 7, 6] = [[[1, 3, 5], [2], [0], [4], [7], [6]],
      [[1, 3], [5], [2], [0, 4], [7], [6]],
      [[1], [3, 5], [2], [0, 4], [7], [6]],
      [[1, 3], [5], [2], [0], [4, 7], [6]],
      [[1], [3, 5], [2], [0], [4, 7], [6]],
      [[1], [3], [5], [2], [0, 4, 7], [6]],
      [[1, 3, 5], [2], [0, 4, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 11 [1, 3, 0, 2, 5, 7, 6, 4] = out63) = true) ∧
    (decide (fastSearch 6 11 [3, 1, 2, 0, 5, 7, 6, 4] = out64) = true) := by decide +kernel

theorem checked60 : fastSearch 6 10 [1, 3, 5, 2, 7, 4, 0, 6] = out60 :=
  of_decide_eq_true checkedBatch60.1

theorem checked61 : fastSearch 6 10 [5, 3, 1, 2, 7, 4, 0, 6] = out61 :=
  of_decide_eq_true checkedBatch60.2.1

theorem next62 : fastNext 6 [1, 3, 5, 2, 0, 4, 7, 6] = [[[1, 3, 5], [2], [0], [4], [7], [6]], [[1, 3], [5], [2], [0, 4], [7], [6]], [[1], [3, 5], [2], [0, 4], [7], [6]], [[1, 3], [5], [2], [0], [4, 7], [6]], [[1], [3, 5], [2], [0], [4, 7], [6]], [[1], [3], [5], [2], [0, 4, 7], [6]], [[1, 3, 5], [2], [0, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch60.2.2.1

theorem checked63 : fastSearch 6 11 [1, 3, 0, 2, 5, 7, 6, 4] = out63 :=
  of_decide_eq_true checkedBatch60.2.2.2.1

theorem checked64 : fastSearch 6 11 [3, 1, 2, 0, 5, 7, 6, 4] = out64 :=
  of_decide_eq_true checkedBatch60.2.2.2.2

def out65 : List Schedule := []

def out66 : List Schedule := []

def out67 : List Schedule := []

def out69 : List Schedule := []

private theorem checkedBatch65 :
    (decide (fastSearch 6 11 [3, 1, 0, 5, 2, 7, 6, 4] = out65) = true) ∧
    (decide (fastSearch 6 11 [1, 3, 5, 2, 0, 7, 6, 4] = out66) = true) ∧
    (decide (fastSearch 6 11 [3, 1, 5, 2, 0, 7, 6, 4] = out67) = true) ∧
    (decide (fastNext 6 [1, 3, 0, 2, 5, 4, 6, 7] = [[[1, 3], [0, 2], [5], [4], [6], [7]],
      [[1, 3], [0], [2, 5], [4], [6], [7]],
      [[1], [3], [0, 2, 5], [4], [6], [7]],
      [[1], [3], [0, 2, 5], [4, 6], [7]],
      [[1], [3], [0, 2, 5], [4], [6, 7]],
      [[1], [3], [0], [2], [5], [4, 6, 7]],
      [[1, 3], [0, 2], [5], [4, 6, 7]],
      [[1, 3], [0], [2, 5], [4, 6, 7]],
      [[1], [3], [0, 2, 5], [4, 6, 7]],
      [[1, 3], [0, 2, 5], [4, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 11 [1, 5, 3, 0, 4, 2, 6, 7] = out69) = true) := by decide +kernel

theorem checked65 : fastSearch 6 11 [3, 1, 0, 5, 2, 7, 6, 4] = out65 :=
  of_decide_eq_true checkedBatch65.1

theorem checked66 : fastSearch 6 11 [1, 3, 5, 2, 0, 7, 6, 4] = out66 :=
  of_decide_eq_true checkedBatch65.2.1

theorem checked67 : fastSearch 6 11 [3, 1, 5, 2, 0, 7, 6, 4] = out67 :=
  of_decide_eq_true checkedBatch65.2.2.1

theorem next68 : fastNext 6 [1, 3, 0, 2, 5, 4, 6, 7] = [[[1, 3], [0, 2], [5], [4], [6], [7]], [[1, 3], [0], [2, 5], [4], [6], [7]], [[1], [3], [0, 2, 5], [4], [6], [7]], [[1], [3], [0, 2, 5], [4, 6], [7]], [[1], [3], [0, 2, 5], [4], [6, 7]], [[1], [3], [0], [2], [5], [4, 6, 7]], [[1, 3], [0, 2], [5], [4, 6, 7]], [[1, 3], [0], [2, 5], [4, 6, 7]], [[1], [3], [0, 2, 5], [4, 6, 7]], [[1, 3], [0, 2, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch65.2.2.2.1

theorem checked69 : fastSearch 6 11 [1, 5, 3, 0, 4, 2, 6, 7] = out69 :=
  of_decide_eq_true checkedBatch65.2.2.2.2

def out70 : List Schedule := []

def out71 : List Schedule := []

def out72 : List Schedule := []

def out73 : List Schedule := []

private theorem checkedBatch70 :
    (decide (fastSearch 6 11 [1, 5, 3, 0, 4, 6, 2, 7] = out70) = true) ∧
    (decide (fastSearch 6 11 [1, 5, 3, 0, 4, 2, 7, 6] = out71) = true) ∧
    (decide (fastSearch 6 11 [1, 0, 3, 5, 4, 7, 6, 2] = out72) = true) ∧
    (decide (fastSearch 6 11 [1, 5, 3, 0, 4, 7, 6, 2] = out73) = true) ∧
    (decide (fastNext 6 [1, 0, 3, 5, 4, 2, 6, 7] = [[[1], [0, 3, 5], [4], [2], [6], [7]],
      [[1], [0, 3, 5], [4], [2, 6], [7]],
      [[1], [0, 3, 5], [4], [2], [6, 7]],
      [[1], [0], [3], [5], [4], [2, 6, 7]],
      [[1], [0, 3, 5], [4], [2, 6, 7]]]) = true) := by decide +kernel

theorem checked70 : fastSearch 6 11 [1, 5, 3, 0, 4, 6, 2, 7] = out70 :=
  of_decide_eq_true checkedBatch70.1

theorem checked71 : fastSearch 6 11 [1, 5, 3, 0, 4, 2, 7, 6] = out71 :=
  of_decide_eq_true checkedBatch70.2.1

theorem checked72 : fastSearch 6 11 [1, 0, 3, 5, 4, 7, 6, 2] = out72 :=
  of_decide_eq_true checkedBatch70.2.2.1

theorem checked73 : fastSearch 6 11 [1, 5, 3, 0, 4, 7, 6, 2] = out73 :=
  of_decide_eq_true checkedBatch70.2.2.2.1

theorem next74 : fastNext 6 [1, 0, 3, 5, 4, 2, 6, 7] = [[[1], [0, 3, 5], [4], [2], [6], [7]], [[1], [0, 3, 5], [4], [2, 6], [7]], [[1], [0, 3, 5], [4], [2], [6, 7]], [[1], [0], [3], [5], [4], [2, 6, 7]], [[1], [0, 3, 5], [4], [2, 6, 7]]] :=
  of_decide_eq_true checkedBatch70.2.2.2.2

def out75 : List Schedule := []

def out76 : List Schedule := []

def out77 : List Schedule := []

def out79 : List Schedule := []

private theorem checkedBatch75 :
    (decide (fastSearch 6 12 [1, 3, 0, 6, 5, 4, 2, 7] = out75) = true) ∧
    (decide (fastSearch 6 11 [1, 3, 0, 5, 4, 7, 2, 6] = out76) = true) ∧
    (decide (fastSearch 6 11 [1, 0, 5, 3, 4, 7, 2, 6] = out77) = true) ∧
    (decide (fastNext 6 [1, 0, 3, 5, 4, 2, 7, 6] = [[[1], [0, 3, 5], [4], [2], [7], [6]],
      [[1], [0, 3], [5], [4], [2, 7], [6]],
      [[1], [0], [3, 5], [4], [2, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 12 [1, 0, 3, 2, 4, 7, 6, 5] = out79) = true) := by decide +kernel

theorem checked75 : fastSearch 6 12 [1, 3, 0, 6, 5, 4, 2, 7] = out75 :=
  of_decide_eq_true checkedBatch75.1

theorem checked76 : fastSearch 6 11 [1, 3, 0, 5, 4, 7, 2, 6] = out76 :=
  of_decide_eq_true checkedBatch75.2.1

theorem checked77 : fastSearch 6 11 [1, 0, 5, 3, 4, 7, 2, 6] = out77 :=
  of_decide_eq_true checkedBatch75.2.2.1

theorem next78 : fastNext 6 [1, 0, 3, 5, 4, 2, 7, 6] = [[[1], [0, 3, 5], [4], [2], [7], [6]], [[1], [0, 3], [5], [4], [2, 7], [6]], [[1], [0], [3, 5], [4], [2, 7], [6]]] :=
  of_decide_eq_true checkedBatch75.2.2.2.1

theorem checked79 : fastSearch 6 12 [1, 0, 3, 2, 4, 7, 6, 5] = out79 :=
  of_decide_eq_true checkedBatch75.2.2.2.2

end MarkedDeterminantCoverage6
