/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction31
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction31.next620
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out621 : List Schedule := []

def out622 : List Schedule := []

def out623 : List Schedule := []

def out624 : List Schedule := []

private theorem checkedBatch620 :
    (decide (fastNext 1 [0, 1, 2, 5, 7, 3, 6, 4] = [[[0, 1, 2], [5], [7], [3], [6], [4]],
      [[0], [1], [2, 5, 7], [3], [6], [4]],
      [[0, 1], [2, 5, 7], [3], [6], [4]],
      [[0, 1, 2, 5, 7], [3], [6], [4]],
      [[0], [1], [2, 5], [7], [3, 6], [4]],
      [[0, 1, 2, 5], [7], [3, 6], [4]],
      [[0], [1], [2], [5, 7], [3, 6], [4]],
      [[0, 1, 2], [5, 7], [3, 6], [4]],
      [[0], [1, 2, 5, 7], [3, 6], [4]],
      [[0, 1, 2, 5, 7], [3, 6], [4]]]) = true) ∧
    (decide (fastSearch 1 11 [2, 1, 0, 5, 7, 3, 6, 4] = out621) = true) ∧
    (decide (fastSearch 1 10 [1, 5, 0, 7, 2, 3, 6, 4] = out622) = true) ∧
    (decide (fastSearch 1 10 [1, 5, 0, 2, 7, 6, 3, 4] = out623) = true) ∧
    (decide (fastSearch 1 10 [1, 0, 5, 7, 2, 6, 3, 4] = out624) = true) := by decide +kernel

theorem next620 : fastNext 1 [0, 1, 2, 5, 7, 3, 6, 4] = [[[0, 1, 2], [5], [7], [3], [6], [4]], [[0], [1], [2, 5, 7], [3], [6], [4]], [[0, 1], [2, 5, 7], [3], [6], [4]], [[0, 1, 2, 5, 7], [3], [6], [4]], [[0], [1], [2, 5], [7], [3, 6], [4]], [[0, 1, 2, 5], [7], [3, 6], [4]], [[0], [1], [2], [5, 7], [3, 6], [4]], [[0, 1, 2], [5, 7], [3, 6], [4]], [[0], [1, 2, 5, 7], [3, 6], [4]], [[0, 1, 2, 5, 7], [3, 6], [4]]] :=
  of_decide_eq_true checkedBatch620.1

theorem checked621 : fastSearch 1 11 [2, 1, 0, 5, 7, 3, 6, 4] = out621 :=
  of_decide_eq_true checkedBatch620.2.1

theorem checked622 : fastSearch 1 10 [1, 5, 0, 7, 2, 3, 6, 4] = out622 :=
  of_decide_eq_true checkedBatch620.2.2.1

theorem checked623 : fastSearch 1 10 [1, 5, 0, 2, 7, 6, 3, 4] = out623 :=
  of_decide_eq_true checkedBatch620.2.2.2.1

theorem checked624 : fastSearch 1 10 [1, 0, 5, 7, 2, 6, 3, 4] = out624 :=
  of_decide_eq_true checkedBatch620.2.2.2.2

def out626 : List Schedule := []

def out627 : List Schedule := []

def out629 : List Schedule := []

private theorem checkedBatch625 :
    (decide (fastNext 1 [1, 0, 5, 2, 7, 3, 6, 4] = [[[1], [0, 5], [2, 7], [3], [6], [4]],
      [[1], [0, 5], [2], [7], [3, 6], [4]],
      [[1], [0], [5], [2, 7], [3, 6], [4]]]) = true) ∧
    (decide (fastSearch 1 11 [0, 5, 2, 1, 7, 3, 6, 4] = out626) = true) ∧
    (decide (fastSearch 1 11 [5, 2, 1, 0, 7, 3, 6, 4] = out627) = true) ∧
    (decide (fastNext 1 [0, 1, 2, 5, 3, 7, 4, 6] = [[[0, 1, 2], [5], [3], [7], [4], [6]],
      [[0], [1], [2, 5], [3, 7], [4], [6]],
      [[0, 1, 2, 5], [3, 7], [4], [6]],
      [[0], [1], [2, 5], [3], [7], [4, 6]],
      [[0, 1, 2, 5], [3], [7], [4, 6]],
      [[0], [1], [2], [5], [3, 7], [4, 6]],
      [[0, 1, 2], [5], [3, 7], [4, 6]],
      [[0, 1], [2, 5], [3, 7], [4, 6]],
      [[0], [1, 2, 5], [3, 7], [4, 6]],
      [[0, 1, 2, 5], [3, 7], [4, 6]]]) = true) ∧
    (decide (fastSearch 1 12 [2, 1, 0, 5, 3, 7, 4, 6] = out629) = true) := by decide +kernel

theorem next625 : fastNext 1 [1, 0, 5, 2, 7, 3, 6, 4] = [[[1], [0, 5], [2, 7], [3], [6], [4]], [[1], [0, 5], [2], [7], [3, 6], [4]], [[1], [0], [5], [2, 7], [3, 6], [4]]] :=
  of_decide_eq_true checkedBatch625.1

theorem checked626 : fastSearch 1 11 [0, 5, 2, 1, 7, 3, 6, 4] = out626 :=
  of_decide_eq_true checkedBatch625.2.1

theorem checked627 : fastSearch 1 11 [5, 2, 1, 0, 7, 3, 6, 4] = out627 :=
  of_decide_eq_true checkedBatch625.2.2.1

theorem next628 : fastNext 1 [0, 1, 2, 5, 3, 7, 4, 6] = [[[0, 1, 2], [5], [3], [7], [4], [6]], [[0], [1], [2, 5], [3, 7], [4], [6]], [[0, 1, 2, 5], [3, 7], [4], [6]], [[0], [1], [2, 5], [3], [7], [4, 6]], [[0, 1, 2, 5], [3], [7], [4, 6]], [[0], [1], [2], [5], [3, 7], [4, 6]], [[0, 1, 2], [5], [3, 7], [4, 6]], [[0, 1], [2, 5], [3, 7], [4, 6]], [[0], [1, 2, 5], [3, 7], [4, 6]], [[0, 1, 2, 5], [3, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch625.2.2.2.1

theorem checked629 : fastSearch 1 12 [2, 1, 0, 5, 3, 7, 4, 6] = out629 :=
  of_decide_eq_true checkedBatch625.2.2.2.2

def out630 : List Schedule := []

def out631 : List Schedule := []

def out633 : List Schedule := []

def out634 : List Schedule := []

private theorem checkedBatch630 :
    (decide (fastSearch 1 12 [0, 5, 3, 2, 1, 7, 4, 6] = out630) = true) ∧
    (decide (fastSearch 1 12 [5, 3, 2, 1, 0, 7, 4, 6] = out631) = true) ∧
    (decide (fastNext 1 [0, 1, 2, 3, 5, 4, 7, 6] = [[[0, 1, 2], [3], [5], [4], [7], [6]],
      [[0], [1], [2, 3, 5], [4], [7], [6]],
      [[0, 1], [2, 3, 5], [4], [7], [6]],
      [[0, 1, 2, 3, 5], [4], [7], [6]],
      [[0], [1], [2, 3], [5], [4, 7], [6]],
      [[0, 1, 2, 3], [5], [4, 7], [6]],
      [[0], [1], [2], [3, 5], [4, 7], [6]],
      [[0, 1, 2], [3, 5], [4, 7], [6]],
      [[0], [1, 2, 3, 5], [4, 7], [6]],
      [[0, 1, 2, 3, 5], [4, 7], [6]]]) = true) ∧
    (decide (fastSearch 1 13 [2, 1, 0, 3, 5, 4, 7, 6] = out633) = true) ∧
    (decide (fastSearch 1 11 [1, 3, 5, 0, 4, 2, 7, 6] = out634) = true) := by decide +kernel

theorem checked630 : fastSearch 1 12 [0, 5, 3, 2, 1, 7, 4, 6] = out630 :=
  of_decide_eq_true checkedBatch630.1

theorem checked631 : fastSearch 1 12 [5, 3, 2, 1, 0, 7, 4, 6] = out631 :=
  of_decide_eq_true checkedBatch630.2.1

theorem next632 : fastNext 1 [0, 1, 2, 3, 5, 4, 7, 6] = [[[0, 1, 2], [3], [5], [4], [7], [6]], [[0], [1], [2, 3, 5], [4], [7], [6]], [[0, 1], [2, 3, 5], [4], [7], [6]], [[0, 1, 2, 3, 5], [4], [7], [6]], [[0], [1], [2, 3], [5], [4, 7], [6]], [[0, 1, 2, 3], [5], [4, 7], [6]], [[0], [1], [2], [3, 5], [4, 7], [6]], [[0, 1, 2], [3, 5], [4, 7], [6]], [[0], [1, 2, 3, 5], [4, 7], [6]], [[0, 1, 2, 3, 5], [4, 7], [6]]] :=
  of_decide_eq_true checkedBatch630.2.2.1

theorem checked633 : fastSearch 1 13 [2, 1, 0, 3, 5, 4, 7, 6] = out633 :=
  of_decide_eq_true checkedBatch630.2.2.2.1

theorem checked634 : fastSearch 1 11 [1, 3, 5, 0, 4, 2, 7, 6] = out634 :=
  of_decide_eq_true checkedBatch630.2.2.2.2

def out635 : List Schedule := []

def out636 : List Schedule := []

def out637 : List Schedule := []

def out638 : List Schedule := []

def out639 : List Schedule := []

private theorem checkedBatch635 :
    (decide (fastSearch 1 10 [1, 5, 3, 2, 0, 7, 4, 6] = out635) = true) ∧
    (decide (fastSearch 1 10 [1, 5, 3, 0, 7, 2, 4, 6] = out636) = true) ∧
    (decide (fastSearch 1 10 [1, 3, 5, 7, 2, 0, 4, 6] = out637) = true) ∧
    (decide (fastSearch 1 10 [3, 1, 5, 7, 2, 0, 4, 6] = out638) = true) ∧
    (decide (fastSearch 1 10 [5, 3, 1, 7, 2, 0, 4, 6] = out639) = true) := by decide +kernel

theorem checked635 : fastSearch 1 10 [1, 5, 3, 2, 0, 7, 4, 6] = out635 :=
  of_decide_eq_true checkedBatch635.1

theorem checked636 : fastSearch 1 10 [1, 5, 3, 0, 7, 2, 4, 6] = out636 :=
  of_decide_eq_true checkedBatch635.2.1

theorem checked637 : fastSearch 1 10 [1, 3, 5, 7, 2, 0, 4, 6] = out637 :=
  of_decide_eq_true checkedBatch635.2.2.1

theorem checked638 : fastSearch 1 10 [3, 1, 5, 7, 2, 0, 4, 6] = out638 :=
  of_decide_eq_true checkedBatch635.2.2.2.1

theorem checked639 : fastSearch 1 10 [5, 3, 1, 7, 2, 0, 4, 6] = out639 :=
  of_decide_eq_true checkedBatch635.2.2.2.2

end MarkedDeterminantCoverage1
