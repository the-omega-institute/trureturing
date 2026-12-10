/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction3
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction3.next60
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out61 : List Schedule := []

def out62 : List Schedule := []

def out63 : List Schedule := []

def out64 : List Schedule := []

private theorem checkedBatch60 :
    (decide (fastNext 2 [1, 4, 2, 0, 3, 5, 6, 7] = [[[1, 4], [2], [0, 3], [5], [6], [7]],
      [[1, 4], [2], [0], [3, 5], [6], [7]],
      [[1], [4], [2], [0, 3, 5], [6], [7]],
      [[1, 4], [2], [0], [3], [5, 6], [7]],
      [[1], [4], [2], [0, 3], [5, 6], [7]],
      [[1], [4], [2], [0], [3, 5, 6], [7]],
      [[1, 4], [2], [0], [3], [5], [6, 7]],
      [[1], [4], [2], [0, 3], [5], [6, 7]],
      [[1], [4], [2], [0], [3, 5], [6, 7]],
      [[1, 4], [2], [0, 3, 5], [6, 7]],
      [[1], [4], [2], [0], [3], [5, 6, 7]],
      [[1, 4], [2], [0, 3], [5, 6, 7]],
      [[1], [4], [2], [0, 3, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 2 12 [1, 0, 2, 4, 6, 5, 3, 7] = out61) = true) ∧
    (decide (fastSearch 2 11 [1, 2, 6, 4, 0, 5, 3, 7] = out62) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 6, 4, 0, 5, 3, 7] = out63) = true) ∧
    (decide (fastSearch 2 11 [1, 2, 4, 0, 6, 5, 7, 3] = out64) = true) := by decide +kernel

theorem next60 : fastNext 2 [1, 4, 2, 0, 3, 5, 6, 7] = [[[1, 4], [2], [0, 3], [5], [6], [7]], [[1, 4], [2], [0], [3, 5], [6], [7]], [[1], [4], [2], [0, 3, 5], [6], [7]], [[1, 4], [2], [0], [3], [5, 6], [7]], [[1], [4], [2], [0, 3], [5, 6], [7]], [[1], [4], [2], [0], [3, 5, 6], [7]], [[1, 4], [2], [0], [3], [5], [6, 7]], [[1], [4], [2], [0, 3], [5], [6, 7]], [[1], [4], [2], [0], [3, 5], [6, 7]], [[1, 4], [2], [0, 3, 5], [6, 7]], [[1], [4], [2], [0], [3], [5, 6, 7]], [[1, 4], [2], [0, 3], [5, 6, 7]], [[1], [4], [2], [0, 3, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch60.1

theorem checked61 : fastSearch 2 12 [1, 0, 2, 4, 6, 5, 3, 7] = out61 :=
  of_decide_eq_true checkedBatch60.2.1

theorem checked62 : fastSearch 2 11 [1, 2, 6, 4, 0, 5, 3, 7] = out62 :=
  of_decide_eq_true checkedBatch60.2.2.1

theorem checked63 : fastSearch 2 11 [2, 1, 6, 4, 0, 5, 3, 7] = out63 :=
  of_decide_eq_true checkedBatch60.2.2.2.1

theorem checked64 : fastSearch 2 11 [1, 2, 4, 0, 6, 5, 7, 3] = out64 :=
  of_decide_eq_true checkedBatch60.2.2.2.2

def out65 : List Schedule := []

def out67 : List Schedule := []

def out68 : List Schedule := []

def out69 : List Schedule := []

private theorem checkedBatch65 :
    (decide (fastSearch 2 11 [1, 2, 0, 6, 4, 5, 7, 3] = out65) = true) ∧
    (decide (fastNext 2 [1, 2, 0, 4, 6, 5, 3, 7] = [[[1], [2], [0, 4, 6], [5], [3], [7]],
      [[1, 2], [0, 4, 6], [5], [3], [7]],
      [[1], [2], [0, 4], [6], [5], [3, 7]],
      [[1], [2], [0], [4, 6], [5], [3, 7]]]) = true) ∧
    (decide (fastSearch 2 12 [1, 0, 4, 2, 6, 5, 3, 7] = out67) = true) ∧
    (decide (fastSearch 2 12 [1, 4, 2, 0, 6, 5, 3, 7] = out68) = true) ∧
    (decide (fastSearch 2 10 [1, 5, 2, 0, 4, 7, 3, 6] = out69) = true) := by decide +kernel

theorem checked65 : fastSearch 2 11 [1, 2, 0, 6, 4, 5, 7, 3] = out65 :=
  of_decide_eq_true checkedBatch65.1

theorem next66 : fastNext 2 [1, 2, 0, 4, 6, 5, 3, 7] = [[[1], [2], [0, 4, 6], [5], [3], [7]], [[1, 2], [0, 4, 6], [5], [3], [7]], [[1], [2], [0, 4], [6], [5], [3, 7]], [[1], [2], [0], [4, 6], [5], [3, 7]]] :=
  of_decide_eq_true checkedBatch65.2.1

theorem checked67 : fastSearch 2 12 [1, 0, 4, 2, 6, 5, 3, 7] = out67 :=
  of_decide_eq_true checkedBatch65.2.2.1

theorem checked68 : fastSearch 2 12 [1, 4, 2, 0, 6, 5, 3, 7] = out68 :=
  of_decide_eq_true checkedBatch65.2.2.2.1

theorem checked69 : fastSearch 2 10 [1, 5, 2, 0, 4, 7, 3, 6] = out69 :=
  of_decide_eq_true checkedBatch65.2.2.2.2

def out70 : List Schedule := []

def out71 : List Schedule := []

def out73 : List Schedule := []

private theorem checkedBatch70 :
    (decide (fastSearch 2 10 [1, 0, 2, 5, 7, 4, 6, 3] = out70) = true) ∧
    (decide (fastSearch 2 10 [1, 5, 2, 0, 7, 4, 6, 3] = out71) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 5, 4, 7, 3, 6] = [[[1], [0, 2, 5], [4], [7], [3], [6]],
      [[1], [0], [2], [5], [4, 7], [3, 6]],
      [[1], [0, 2, 5], [4, 7], [3, 6]]]) = true) ∧
    (decide (fastSearch 2 11 [1, 5, 4, 2, 0, 7, 3, 6] = out73) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 4, 5, 3, 7, 6] = [[[1], [0, 2, 4], [5], [3], [7], [6]],
      [[1], [0], [2], [4, 5], [3, 7], [6]],
      [[1], [0, 2, 4, 5], [3, 7], [6]]]) = true) := by decide +kernel

theorem checked70 : fastSearch 2 10 [1, 0, 2, 5, 7, 4, 6, 3] = out70 :=
  of_decide_eq_true checkedBatch70.1

theorem checked71 : fastSearch 2 10 [1, 5, 2, 0, 7, 4, 6, 3] = out71 :=
  of_decide_eq_true checkedBatch70.2.1

theorem next72 : fastNext 2 [1, 0, 2, 5, 4, 7, 3, 6] = [[[1], [0, 2, 5], [4], [7], [3], [6]], [[1], [0], [2], [5], [4, 7], [3, 6]], [[1], [0, 2, 5], [4, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch70.2.2.1

theorem checked73 : fastSearch 2 11 [1, 5, 4, 2, 0, 7, 3, 6] = out73 :=
  of_decide_eq_true checkedBatch70.2.2.2.1

theorem next74 : fastNext 2 [1, 0, 2, 4, 5, 3, 7, 6] = [[[1], [0, 2, 4], [5], [3], [7], [6]], [[1], [0], [2], [4, 5], [3, 7], [6]], [[1], [0, 2, 4, 5], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch70.2.2.2.2

def out75 : List Schedule := []

def out76 : List Schedule := []

def out77 : List Schedule := []

def out79 : List Schedule := []

private theorem checkedBatch75 :
    (decide (fastSearch 2 11 [4, 1, 2, 5, 0, 3, 7, 6] = out75) = true) ∧
    (decide (fastSearch 2 11 [4, 1, 2, 0, 5, 7, 3, 6] = out76) = true) ∧
    (decide (fastSearch 2 11 [1, 4, 2, 5, 0, 7, 3, 6] = out77) = true) ∧
    (decide (fastNext 2 [1, 4, 2, 0, 5, 3, 7, 6] = [[[1, 4], [2], [0, 5], [3], [7], [6]],
      [[1, 4], [2], [0], [5], [3, 7], [6]],
      [[1], [4], [2], [0, 5], [3, 7], [6]]]) = true) ∧
    (decide (fastSearch 2 12 [1, 0, 2, 4, 3, 7, 6, 5] = out79) = true) := by decide +kernel

theorem checked75 : fastSearch 2 11 [4, 1, 2, 5, 0, 3, 7, 6] = out75 :=
  of_decide_eq_true checkedBatch75.1

theorem checked76 : fastSearch 2 11 [4, 1, 2, 0, 5, 7, 3, 6] = out76 :=
  of_decide_eq_true checkedBatch75.2.1

theorem checked77 : fastSearch 2 11 [1, 4, 2, 5, 0, 7, 3, 6] = out77 :=
  of_decide_eq_true checkedBatch75.2.2.1

theorem next78 : fastNext 2 [1, 4, 2, 0, 5, 3, 7, 6] = [[[1, 4], [2], [0, 5], [3], [7], [6]], [[1, 4], [2], [0], [5], [3, 7], [6]], [[1], [4], [2], [0, 5], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch75.2.2.2.1

theorem checked79 : fastSearch 2 12 [1, 0, 2, 4, 3, 7, 6, 5] = out79 :=
  of_decide_eq_true checkedBatch75.2.2.2.2

end MarkedDeterminantCoverage2
