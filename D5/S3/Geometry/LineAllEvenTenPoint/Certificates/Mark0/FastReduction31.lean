/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction31
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction31.checked620
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out620 : List Schedule := []

def out622 : List Schedule := []

def out623 : List Schedule := []

def out624 : List Schedule := []

private theorem checkedBatch620 :
    (decide (fastSearch 0 11 [5, 3, 1, 0, 7, 4, 2, 6] = out620) = true) ∧
    (decide (fastNext 0 [0, 1, 3, 5, 2, 4, 7, 6] = [[[0], [1, 3, 5], [2], [4], [7], [6]],
      [[0], [1, 3], [5], [2, 4], [7], [6]],
      [[0], [1], [3, 5], [2, 4], [7], [6]],
      [[0, 1, 3, 5], [2, 4], [7], [6]],
      [[0], [1, 3], [5], [2], [4, 7], [6]],
      [[0], [1], [3, 5], [2], [4, 7], [6]],
      [[0, 1, 3, 5], [2], [4, 7], [6]],
      [[0], [1], [3], [5], [2, 4, 7], [6]],
      [[0, 1], [3], [5], [2, 4, 7], [6]],
      [[0, 1, 3], [5], [2, 4, 7], [6]],
      [[0], [1, 3, 5], [2, 4, 7], [6]],
      [[0, 1, 3, 5], [2, 4, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 12 [3, 1, 0, 5, 2, 4, 7, 6] = out622) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 1, 2, 7, 5, 6, 4] = out623) = true) ∧
    (decide (fastSearch 0 11 [0, 1, 3, 7, 5, 2, 6, 4] = out624) = true) := by decide +kernel

theorem checked620 : fastSearch 0 11 [5, 3, 1, 0, 7, 4, 2, 6] = out620 :=
  of_decide_eq_true checkedBatch620.1

theorem next621 : fastNext 0 [0, 1, 3, 5, 2, 4, 7, 6] = [[[0], [1, 3, 5], [2], [4], [7], [6]], [[0], [1, 3], [5], [2, 4], [7], [6]], [[0], [1], [3, 5], [2, 4], [7], [6]], [[0, 1, 3, 5], [2, 4], [7], [6]], [[0], [1, 3], [5], [2], [4, 7], [6]], [[0], [1], [3, 5], [2], [4, 7], [6]], [[0, 1, 3, 5], [2], [4, 7], [6]], [[0], [1], [3], [5], [2, 4, 7], [6]], [[0, 1], [3], [5], [2, 4, 7], [6]], [[0, 1, 3], [5], [2, 4, 7], [6]], [[0], [1, 3, 5], [2, 4, 7], [6]], [[0, 1, 3, 5], [2, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch620.2.1

theorem checked622 : fastSearch 0 12 [3, 1, 0, 5, 2, 4, 7, 6] = out622 :=
  of_decide_eq_true checkedBatch620.2.2.1

theorem checked623 : fastSearch 0 11 [0, 3, 1, 2, 7, 5, 6, 4] = out623 :=
  of_decide_eq_true checkedBatch620.2.2.2.1

theorem checked624 : fastSearch 0 11 [0, 1, 3, 7, 5, 2, 6, 4] = out624 :=
  of_decide_eq_true checkedBatch620.2.2.2.2

def out625 : List Schedule := []

def out626 : List Schedule := []

def out628 : List Schedule := []

def out629 : List Schedule := []

private theorem checkedBatch625 :
    (decide (fastSearch 0 11 [1, 0, 3, 7, 5, 2, 6, 4] = out625) = true) ∧
    (decide (fastSearch 0 11 [3, 1, 0, 7, 5, 2, 6, 4] = out626) = true) ∧
    (decide (fastNext 0 [0, 1, 3, 2, 5, 7, 6, 4] = [[[0], [1, 3], [2, 5], [7], [6], [4]],
      [[0], [1, 3], [2], [5, 7], [6], [4]],
      [[0], [1], [3], [2, 5, 7], [6], [4]],
      [[0, 1], [3], [2, 5, 7], [6], [4]],
      [[0, 1, 3], [2, 5, 7], [6], [4]]]) = true) ∧
    (decide (fastSearch 0 12 [1, 0, 3, 2, 5, 7, 6, 4] = out628) = true) ∧
    (decide (fastSearch 0 12 [3, 1, 0, 2, 5, 7, 6, 4] = out629) = true) := by decide +kernel

theorem checked625 : fastSearch 0 11 [1, 0, 3, 7, 5, 2, 6, 4] = out625 :=
  of_decide_eq_true checkedBatch625.1

theorem checked626 : fastSearch 0 11 [3, 1, 0, 7, 5, 2, 6, 4] = out626 :=
  of_decide_eq_true checkedBatch625.2.1

theorem next627 : fastNext 0 [0, 1, 3, 2, 5, 7, 6, 4] = [[[0], [1, 3], [2, 5], [7], [6], [4]], [[0], [1, 3], [2], [5, 7], [6], [4]], [[0], [1], [3], [2, 5, 7], [6], [4]], [[0, 1], [3], [2, 5, 7], [6], [4]], [[0, 1, 3], [2, 5, 7], [6], [4]]] :=
  of_decide_eq_true checkedBatch625.2.2.1

theorem checked628 : fastSearch 0 12 [1, 0, 3, 2, 5, 7, 6, 4] = out628 :=
  of_decide_eq_true checkedBatch625.2.2.2.1

theorem checked629 : fastSearch 0 12 [3, 1, 0, 2, 5, 7, 6, 4] = out629 :=
  of_decide_eq_true checkedBatch625.2.2.2.2

def out630 : List Schedule := []

def out631 : List Schedule := []

def out633 : List Schedule := []

def out634 : List Schedule := []

private theorem checkedBatch630 :
    (decide (fastSearch 0 12 [0, 3, 1, 5, 2, 7, 6, 4] = out630) = true) ∧
    (decide (fastSearch 0 12 [3, 1, 0, 5, 2, 7, 6, 4] = out631) = true) ∧
    (decide (fastNext 0 [0, 1, 3, 2, 5, 4, 6, 7] = [[[0], [1, 3], [2, 5], [4], [6], [7]],
      [[0], [1, 3], [2], [5], [4, 6], [7]],
      [[0], [1], [3], [2, 5], [4, 6], [7]],
      [[0, 1, 3], [2, 5], [4, 6], [7]],
      [[0], [1, 3], [2], [5], [4], [6, 7]],
      [[0], [1], [3], [2, 5], [4], [6, 7]],
      [[0, 1, 3], [2, 5], [4], [6, 7]],
      [[0], [1], [3], [2], [5], [4, 6, 7]],
      [[0, 1], [3], [2], [5], [4, 6, 7]],
      [[0, 1, 3], [2], [5], [4, 6, 7]],
      [[0], [1, 3], [2, 5], [4, 6, 7]],
      [[0, 1, 3], [2, 5], [4, 6, 7]]]) = true) ∧
    (decide (fastSearch 0 13 [3, 2, 1, 0, 5, 4, 6, 7] = out633) = true) ∧
    (decide (fastSearch 0 12 [0, 5, 2, 1, 4, 3, 6, 7] = out634) = true) := by decide +kernel

theorem checked630 : fastSearch 0 12 [0, 3, 1, 5, 2, 7, 6, 4] = out630 :=
  of_decide_eq_true checkedBatch630.1

theorem checked631 : fastSearch 0 12 [3, 1, 0, 5, 2, 7, 6, 4] = out631 :=
  of_decide_eq_true checkedBatch630.2.1

theorem next632 : fastNext 0 [0, 1, 3, 2, 5, 4, 6, 7] = [[[0], [1, 3], [2, 5], [4], [6], [7]], [[0], [1, 3], [2], [5], [4, 6], [7]], [[0], [1], [3], [2, 5], [4, 6], [7]], [[0, 1, 3], [2, 5], [4, 6], [7]], [[0], [1, 3], [2], [5], [4], [6, 7]], [[0], [1], [3], [2, 5], [4], [6, 7]], [[0, 1, 3], [2, 5], [4], [6, 7]], [[0], [1], [3], [2], [5], [4, 6, 7]], [[0, 1], [3], [2], [5], [4, 6, 7]], [[0, 1, 3], [2], [5], [4, 6, 7]], [[0], [1, 3], [2, 5], [4, 6, 7]], [[0, 1, 3], [2, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch630.2.2.1

theorem checked633 : fastSearch 0 13 [3, 2, 1, 0, 5, 4, 6, 7] = out633 :=
  of_decide_eq_true checkedBatch630.2.2.2.1

theorem checked634 : fastSearch 0 12 [0, 5, 2, 1, 4, 3, 6, 7] = out634 :=
  of_decide_eq_true checkedBatch630.2.2.2.2

def out635 : List Schedule := []

def out636 : List Schedule := []

def out637 : List Schedule := []

def out638 : List Schedule := []

private theorem checkedBatch635 :
    (decide (fastSearch 0 10 [0, 5, 2, 6, 1, 4, 3, 7] = out635) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 2, 1, 6, 4, 7, 3] = out636) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 5, 6, 1, 4, 7, 3] = out637) = true) ∧
    (decide (fastSearch 0 10 [5, 2, 0, 6, 1, 4, 7, 3] = out638) = true) ∧
    (decide (fastNext 0 [0, 2, 5, 1, 6, 4, 3, 7] = [[[0], [2, 5], [1, 6], [4], [3], [7]],
      [[0], [2, 5], [1], [6], [4], [3, 7]],
      [[0], [2], [5], [1, 6], [4], [3, 7]],
      [[0, 2, 5], [1, 6], [4], [3, 7]]]) = true) := by decide +kernel

theorem checked635 : fastSearch 0 10 [0, 5, 2, 6, 1, 4, 3, 7] = out635 :=
  of_decide_eq_true checkedBatch635.1

theorem checked636 : fastSearch 0 10 [0, 5, 2, 1, 6, 4, 7, 3] = out636 :=
  of_decide_eq_true checkedBatch635.2.1

theorem checked637 : fastSearch 0 10 [0, 2, 5, 6, 1, 4, 7, 3] = out637 :=
  of_decide_eq_true checkedBatch635.2.2.1

theorem checked638 : fastSearch 0 10 [5, 2, 0, 6, 1, 4, 7, 3] = out638 :=
  of_decide_eq_true checkedBatch635.2.2.2.1

theorem next639 : fastNext 0 [0, 2, 5, 1, 6, 4, 3, 7] = [[[0], [2, 5], [1, 6], [4], [3], [7]], [[0], [2, 5], [1], [6], [4], [3, 7]], [[0], [2], [5], [1, 6], [4], [3, 7]], [[0, 2, 5], [1, 6], [4], [3, 7]]] :=
  of_decide_eq_true checkedBatch635.2.2.2.2

end MarkedDeterminantCoverage0
