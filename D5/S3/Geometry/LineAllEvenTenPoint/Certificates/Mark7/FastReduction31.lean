/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction31
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction31.checked620
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out620 : List Schedule := []

def out621 : List Schedule := []

def out622 : List Schedule := []

def out624 : List Schedule := []

private theorem checkedBatch620 :
    (decide (fastSearch 7 10 [5, 4, 2, 0, 1, 6, 7, 3] = out620) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 5, 4, 6, 1, 7, 3] = out621) = true) ∧
    (decide (fastSearch 7 10 [5, 4, 2, 0, 6, 1, 7, 3] = out622) = true) ∧
    (decide (fastNext 7 [0, 2, 4, 5, 1, 6, 3, 7] = [[[0, 2, 4], [5], [1], [6], [3], [7]],
      [[0, 2], [4, 5], [1], [6], [3], [7]],
      [[0], [2, 4, 5], [1], [6], [3], [7]],
      [[0, 2], [4], [5], [1, 6], [3], [7]],
      [[0], [2, 4], [5], [1, 6], [3], [7]],
      [[0], [2], [4, 5], [1, 6], [3], [7]],
      [[0, 2, 4], [5], [1], [6], [3, 7]],
      [[0], [2, 4, 5], [1], [6], [3, 7]],
      [[0, 2, 4, 5], [1], [6], [3, 7]],
      [[0, 2], [4, 5], [1, 6], [3, 7]],
      [[0, 2, 4, 5], [1, 6], [3, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [4, 2, 0, 5, 1, 6, 3, 7] = out624) = true) := by decide +kernel

theorem checked620 : fastSearch 7 10 [5, 4, 2, 0, 1, 6, 7, 3] = out620 :=
  of_decide_eq_true checkedBatch620.1

theorem checked621 : fastSearch 7 10 [2, 0, 5, 4, 6, 1, 7, 3] = out621 :=
  of_decide_eq_true checkedBatch620.2.1

theorem checked622 : fastSearch 7 10 [5, 4, 2, 0, 6, 1, 7, 3] = out622 :=
  of_decide_eq_true checkedBatch620.2.2.1

theorem next623 : fastNext 7 [0, 2, 4, 5, 1, 6, 3, 7] = [[[0, 2, 4], [5], [1], [6], [3], [7]], [[0, 2], [4, 5], [1], [6], [3], [7]], [[0], [2, 4, 5], [1], [6], [3], [7]], [[0, 2], [4], [5], [1, 6], [3], [7]], [[0], [2, 4], [5], [1, 6], [3], [7]], [[0], [2], [4, 5], [1, 6], [3], [7]], [[0, 2, 4], [5], [1], [6], [3, 7]], [[0], [2, 4, 5], [1], [6], [3, 7]], [[0, 2, 4, 5], [1], [6], [3, 7]], [[0, 2], [4, 5], [1, 6], [3, 7]], [[0, 2, 4, 5], [1, 6], [3, 7]]] :=
  of_decide_eq_true checkedBatch620.2.2.2.1

theorem checked624 : fastSearch 7 11 [4, 2, 0, 5, 1, 6, 3, 7] = out624 :=
  of_decide_eq_true checkedBatch620.2.2.2.2

def out625 : List Schedule := []

def out626 : List Schedule := []

def out627 : List Schedule := []

def out628 : List Schedule := []

def out629 : List Schedule := []

private theorem checkedBatch625 :
    (decide (fastSearch 7 11 [4, 2, 0, 1, 5, 3, 7, 6] = out625) = true) ∧
    (decide (fastSearch 7 11 [4, 2, 0, 1, 5, 7, 6, 3] = out626) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 4, 5, 1, 7, 6, 3] = out627) = true) ∧
    (decide (fastSearch 7 11 [0, 4, 2, 5, 1, 7, 6, 3] = out628) = true) ∧
    (decide (fastSearch 7 11 [4, 2, 0, 5, 1, 7, 6, 3] = out629) = true) := by decide +kernel

theorem checked625 : fastSearch 7 11 [4, 2, 0, 1, 5, 3, 7, 6] = out625 :=
  of_decide_eq_true checkedBatch625.1

theorem checked626 : fastSearch 7 11 [4, 2, 0, 1, 5, 7, 6, 3] = out626 :=
  of_decide_eq_true checkedBatch625.2.1

theorem checked627 : fastSearch 7 11 [2, 0, 4, 5, 1, 7, 6, 3] = out627 :=
  of_decide_eq_true checkedBatch625.2.2.1

theorem checked628 : fastSearch 7 11 [0, 4, 2, 5, 1, 7, 6, 3] = out628 :=
  of_decide_eq_true checkedBatch625.2.2.2.1

theorem checked629 : fastSearch 7 11 [4, 2, 0, 5, 1, 7, 6, 3] = out629 :=
  of_decide_eq_true checkedBatch625.2.2.2.2

def out631 : List Schedule := []

def out632 : List Schedule := []

def out633 : List Schedule := []

def out634 : List Schedule := []

private theorem checkedBatch630 :
    (decide (fastNext 7 [0, 2, 4, 1, 5, 3, 6, 7] = [[[0, 2, 4], [1], [5], [3], [6], [7]],
      [[0, 2], [4], [1, 5], [3], [6], [7]],
      [[0], [2, 4], [1, 5], [3], [6], [7]],
      [[0, 2], [4], [1], [5], [3, 6], [7]],
      [[0], [2, 4], [1], [5], [3, 6], [7]],
      [[0], [2], [4], [1, 5], [3, 6], [7]],
      [[0, 2, 4], [1, 5], [3, 6], [7]],
      [[0, 2, 4], [1], [5], [3], [6, 7]],
      [[0, 2, 4], [1], [5], [3, 6, 7]],
      [[0, 2], [4], [1, 5], [3, 6, 7]],
      [[0], [2, 4], [1, 5], [3, 6, 7]],
      [[0, 2, 4], [1, 5], [3, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 4, 1, 0, 3, 6, 5, 7] = out631) = true) ∧
    (decide (fastSearch 7 9 [4, 2, 6, 0, 1, 3, 5, 7] = out632) = true) ∧
    (decide (fastSearch 7 9 [2, 4, 6, 0, 3, 1, 5, 7] = out633) = true) ∧
    (decide (fastSearch 7 9 [4, 2, 0, 6, 1, 5, 3, 7] = out634) = true) := by decide +kernel

theorem next630 : fastNext 7 [0, 2, 4, 1, 5, 3, 6, 7] = [[[0, 2, 4], [1], [5], [3], [6], [7]], [[0, 2], [4], [1, 5], [3], [6], [7]], [[0], [2, 4], [1, 5], [3], [6], [7]], [[0, 2], [4], [1], [5], [3, 6], [7]], [[0], [2, 4], [1], [5], [3, 6], [7]], [[0], [2], [4], [1, 5], [3, 6], [7]], [[0, 2, 4], [1, 5], [3, 6], [7]], [[0, 2, 4], [1], [5], [3], [6, 7]], [[0, 2, 4], [1], [5], [3, 6, 7]], [[0, 2], [4], [1, 5], [3, 6, 7]], [[0], [2, 4], [1, 5], [3, 6, 7]], [[0, 2, 4], [1, 5], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch630.1

theorem checked631 : fastSearch 7 11 [2, 4, 1, 0, 3, 6, 5, 7] = out631 :=
  of_decide_eq_true checkedBatch630.2.1

theorem checked632 : fastSearch 7 9 [4, 2, 6, 0, 1, 3, 5, 7] = out632 :=
  of_decide_eq_true checkedBatch630.2.2.1

theorem checked633 : fastSearch 7 9 [2, 4, 6, 0, 3, 1, 5, 7] = out633 :=
  of_decide_eq_true checkedBatch630.2.2.2.1

theorem checked634 : fastSearch 7 9 [4, 2, 0, 6, 1, 5, 3, 7] = out634 :=
  of_decide_eq_true checkedBatch630.2.2.2.2

def out635 : List Schedule := []

def out636 : List Schedule := []

def out637 : List Schedule := []

def out638 : List Schedule := []

def out639 : List Schedule := []

private theorem checkedBatch635 :
    (decide (fastSearch 7 9 [2, 4, 6, 0, 1, 5, 3, 7] = out635) = true) ∧
    (decide (fastSearch 7 9 [2, 4, 0, 6, 5, 3, 1, 7] = out636) = true) ∧
    (decide (fastSearch 7 9 [4, 2, 6, 0, 5, 3, 1, 7] = out637) = true) ∧
    (decide (fastSearch 7 9 [4, 2, 6, 0, 3, 1, 7, 5] = out638) = true) ∧
    (decide (fastSearch 7 9 [4, 2, 6, 0, 1, 7, 5, 3] = out639) = true) := by decide +kernel

theorem checked635 : fastSearch 7 9 [2, 4, 6, 0, 1, 5, 3, 7] = out635 :=
  of_decide_eq_true checkedBatch635.1

theorem checked636 : fastSearch 7 9 [2, 4, 0, 6, 5, 3, 1, 7] = out636 :=
  of_decide_eq_true checkedBatch635.2.1

theorem checked637 : fastSearch 7 9 [4, 2, 6, 0, 5, 3, 1, 7] = out637 :=
  of_decide_eq_true checkedBatch635.2.2.1

theorem checked638 : fastSearch 7 9 [4, 2, 6, 0, 3, 1, 7, 5] = out638 :=
  of_decide_eq_true checkedBatch635.2.2.2.1

theorem checked639 : fastSearch 7 9 [4, 2, 6, 0, 1, 7, 5, 3] = out639 :=
  of_decide_eq_true checkedBatch635.2.2.2.2

end MarkedDeterminantCoverage7
