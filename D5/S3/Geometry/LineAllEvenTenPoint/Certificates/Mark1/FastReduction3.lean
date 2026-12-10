/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction3
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction3.checked60
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out60 : List Schedule := []

def out61 : List Schedule := []

def out62 : List Schedule := []

def out63 : List Schedule := []

def out64 : List Schedule := []

private theorem checkedBatch60 :
    (decide (fastSearch 1 10 [1, 0, 5, 4, 7, 3, 2, 6] = out60) = true) ∧
    (decide (fastSearch 1 10 [1, 4, 0, 5, 3, 7, 6, 2] = out61) = true) ∧
    (decide (fastSearch 1 10 [1, 0, 5, 4, 3, 7, 6, 2] = out62) = true) ∧
    (decide (fastSearch 1 10 [1, 0, 4, 5, 7, 3, 6, 2] = out63) = true) ∧
    (decide (fastSearch 1 10 [1, 5, 4, 0, 7, 3, 6, 2] = out64) = true) := by decide +kernel

theorem checked60 : fastSearch 1 10 [1, 0, 5, 4, 7, 3, 2, 6] = out60 :=
  of_decide_eq_true checkedBatch60.1

theorem checked61 : fastSearch 1 10 [1, 4, 0, 5, 3, 7, 6, 2] = out61 :=
  of_decide_eq_true checkedBatch60.2.1

theorem checked62 : fastSearch 1 10 [1, 0, 5, 4, 3, 7, 6, 2] = out62 :=
  of_decide_eq_true checkedBatch60.2.2.1

theorem checked63 : fastSearch 1 10 [1, 0, 4, 5, 7, 3, 6, 2] = out63 :=
  of_decide_eq_true checkedBatch60.2.2.2.1

theorem checked64 : fastSearch 1 10 [1, 5, 4, 0, 7, 3, 6, 2] = out64 :=
  of_decide_eq_true checkedBatch60.2.2.2.2

def out68 : List Schedule := []

def out69 : List Schedule := []

private theorem checkedBatch65 :
    (decide (fastNext 1 [1, 0, 4, 5, 3, 7, 2, 6] = [[[1], [0, 4, 5], [3], [7], [2], [6]],
      [[1], [0, 4], [5], [3, 7], [2], [6]],
      [[1], [0], [4, 5], [3, 7], [2], [6]],
      [[1], [0, 4], [5], [3], [7], [2, 6]],
      [[1], [0], [4, 5], [3], [7], [2, 6]],
      [[1], [0], [4], [5], [3, 7], [2, 6]],
      [[1], [0, 4, 5], [3, 7], [2, 6]]]) = true) ∧
    (decide (fastNext 1 [1, 0, 4, 3, 5, 2, 7, 6] = [[[1], [0, 4], [3, 5], [2], [7], [6]],
      [[1], [0, 4], [3], [5], [2, 7], [6]],
      [[1], [0], [4], [3, 5], [2, 7], [6]]]) = true) ∧
    (decide (fastNext 1 [1, 0, 4, 3, 2, 5, 6, 7] = [[[1], [0, 4], [3], [2, 5], [6], [7]],
      [[1], [0, 4], [3], [2], [5, 6], [7]],
      [[1], [0], [4], [3], [2, 5, 6], [7]],
      [[1], [0, 4], [3], [2], [5], [6, 7]],
      [[1], [0], [4], [3], [2, 5], [6, 7]],
      [[1], [0], [4], [3], [2], [5, 6, 7]]]) = true) ∧
    (decide (fastSearch 1 13 [4, 3, 2, 1, 0, 5, 6, 7] = out68) = true) ∧
    (decide (fastSearch 1 11 [3, 1, 5, 2, 0, 4, 6, 7] = out69) = true) := by decide +kernel

theorem next65 : fastNext 1 [1, 0, 4, 5, 3, 7, 2, 6] = [[[1], [0, 4, 5], [3], [7], [2], [6]], [[1], [0, 4], [5], [3, 7], [2], [6]], [[1], [0], [4, 5], [3, 7], [2], [6]], [[1], [0, 4], [5], [3], [7], [2, 6]], [[1], [0], [4, 5], [3], [7], [2, 6]], [[1], [0], [4], [5], [3, 7], [2, 6]], [[1], [0, 4, 5], [3, 7], [2, 6]]] :=
  of_decide_eq_true checkedBatch65.1

theorem next66 : fastNext 1 [1, 0, 4, 3, 5, 2, 7, 6] = [[[1], [0, 4], [3, 5], [2], [7], [6]], [[1], [0, 4], [3], [5], [2, 7], [6]], [[1], [0], [4], [3, 5], [2, 7], [6]]] :=
  of_decide_eq_true checkedBatch65.2.1

theorem next67 : fastNext 1 [1, 0, 4, 3, 2, 5, 6, 7] = [[[1], [0, 4], [3], [2, 5], [6], [7]], [[1], [0, 4], [3], [2], [5, 6], [7]], [[1], [0], [4], [3], [2, 5, 6], [7]], [[1], [0, 4], [3], [2], [5], [6, 7]], [[1], [0], [4], [3], [2, 5], [6, 7]], [[1], [0], [4], [3], [2], [5, 6, 7]]] :=
  of_decide_eq_true checkedBatch65.2.2.1

theorem checked68 : fastSearch 1 13 [4, 3, 2, 1, 0, 5, 6, 7] = out68 :=
  of_decide_eq_true checkedBatch65.2.2.2.1

theorem checked69 : fastSearch 1 11 [3, 1, 5, 2, 0, 4, 6, 7] = out69 :=
  of_decide_eq_true checkedBatch65.2.2.2.2

def out70 : List Schedule := []

def out71 : List Schedule := []

def out72 : List Schedule := []

def out73 : List Schedule := []

def out74 : List Schedule := []

private theorem checkedBatch70 :
    (decide (fastSearch 1 11 [3, 1, 2, 0, 5, 6, 4, 7] = out70) = true) ∧
    (decide (fastSearch 1 11 [3, 1, 0, 5, 2, 6, 4, 7] = out71) = true) ∧
    (decide (fastSearch 1 11 [3, 1, 2, 0, 5, 4, 7, 6] = out72) = true) ∧
    (decide (fastSearch 1 11 [3, 1, 0, 5, 2, 4, 7, 6] = out73) = true) ∧
    (decide (fastSearch 1 11 [3, 1, 0, 2, 5, 7, 6, 4] = out74) = true) := by decide +kernel

theorem checked70 : fastSearch 1 11 [3, 1, 2, 0, 5, 6, 4, 7] = out70 :=
  of_decide_eq_true checkedBatch70.1

theorem checked71 : fastSearch 1 11 [3, 1, 0, 5, 2, 6, 4, 7] = out71 :=
  of_decide_eq_true checkedBatch70.2.1

theorem checked72 : fastSearch 1 11 [3, 1, 2, 0, 5, 4, 7, 6] = out72 :=
  of_decide_eq_true checkedBatch70.2.2.1

theorem checked73 : fastSearch 1 11 [3, 1, 0, 5, 2, 4, 7, 6] = out73 :=
  of_decide_eq_true checkedBatch70.2.2.2.1

theorem checked74 : fastSearch 1 11 [3, 1, 0, 2, 5, 7, 6, 4] = out74 :=
  of_decide_eq_true checkedBatch70.2.2.2.2

def out75 : List Schedule := []

def out77 : List Schedule := []

def out78 : List Schedule := []

def out79 : List Schedule := []

private theorem checkedBatch75 :
    (decide (fastSearch 1 11 [3, 1, 5, 2, 0, 7, 6, 4] = out75) = true) ∧
    (decide (fastNext 1 [3, 1, 0, 2, 5, 4, 6, 7] = [[[3], [1], [0, 2, 5], [4], [6], [7]],
      [[3], [1], [0, 2], [5], [4, 6], [7]],
      [[3], [1], [0], [2, 5], [4, 6], [7]],
      [[3], [1], [0, 2], [5], [4], [6, 7]],
      [[3], [1], [0], [2, 5], [4], [6, 7]],
      [[3], [1], [0], [2], [5], [4, 6, 7]],
      [[3], [1], [0, 2, 5], [4, 6, 7]]]) = true) ∧
    (decide (fastSearch 1 10 [5, 1, 0, 3, 6, 2, 4, 7] = out77) = true) ∧
    (decide (fastSearch 1 10 [0, 1, 5, 6, 3, 4, 2, 7] = out78) = true) ∧
    (decide (fastSearch 1 10 [5, 1, 0, 6, 3, 4, 2, 7] = out79) = true) := by decide +kernel

theorem checked75 : fastSearch 1 11 [3, 1, 5, 2, 0, 7, 6, 4] = out75 :=
  of_decide_eq_true checkedBatch75.1

theorem next76 : fastNext 1 [3, 1, 0, 2, 5, 4, 6, 7] = [[[3], [1], [0, 2, 5], [4], [6], [7]], [[3], [1], [0, 2], [5], [4, 6], [7]], [[3], [1], [0], [2, 5], [4, 6], [7]], [[3], [1], [0, 2], [5], [4], [6, 7]], [[3], [1], [0], [2, 5], [4], [6, 7]], [[3], [1], [0], [2], [5], [4, 6, 7]], [[3], [1], [0, 2, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch75.2.1

theorem checked77 : fastSearch 1 10 [5, 1, 0, 3, 6, 2, 4, 7] = out77 :=
  of_decide_eq_true checkedBatch75.2.2.1

theorem checked78 : fastSearch 1 10 [0, 1, 5, 6, 3, 4, 2, 7] = out78 :=
  of_decide_eq_true checkedBatch75.2.2.2.1

theorem checked79 : fastSearch 1 10 [5, 1, 0, 6, 3, 4, 2, 7] = out79 :=
  of_decide_eq_true checkedBatch75.2.2.2.2

end MarkedDeterminantCoverage1
