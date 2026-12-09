/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction31
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction31.checked620
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out620 : List Schedule := []

def out622 : List Schedule := []

def out624 : List Schedule := []

private theorem checkedBatch620 :
    (decide (fastSearch 6 10 [4, 0, 3, 7, 1, 6, 5, 2] = out620) = true) ∧
    (decide (fastNext 6 [0, 4, 3, 1, 7, 2, 5, 6] = [[[0, 4], [3], [1, 7], [2], [5], [6]],
      [[0, 4], [3], [1], [7], [2, 5], [6]],
      [[0], [4], [3], [1, 7], [2, 5], [6]],
      [[0, 4], [3], [1, 7], [2, 5, 6]]]) = true) ∧
    (decide (fastSearch 6 11 [4, 0, 3, 1, 7, 2, 6, 5] = out622) = true) ∧
    (decide (fastNext 6 [0, 4, 1, 3, 2, 7, 5, 6] = [[[0, 4], [1, 3], [2], [7], [5], [6]],
      [[0, 4], [1], [3], [2, 7], [5], [6]],
      [[0], [4], [1, 3], [2, 7], [5], [6]],
      [[0, 4], [1, 3], [2, 7], [5, 6]]]) = true) ∧
    (decide (fastSearch 6 12 [0, 1, 4, 3, 7, 5, 2, 6] = out624) = true) := by decide +kernel

theorem checked620 : fastSearch 6 10 [4, 0, 3, 7, 1, 6, 5, 2] = out620 :=
  of_decide_eq_true checkedBatch620.1

theorem next621 : fastNext 6 [0, 4, 3, 1, 7, 2, 5, 6] = [[[0, 4], [3], [1, 7], [2], [5], [6]], [[0, 4], [3], [1], [7], [2, 5], [6]], [[0], [4], [3], [1, 7], [2, 5], [6]], [[0, 4], [3], [1, 7], [2, 5, 6]]] :=
  of_decide_eq_true checkedBatch620.2.1

theorem checked622 : fastSearch 6 11 [4, 0, 3, 1, 7, 2, 6, 5] = out622 :=
  of_decide_eq_true checkedBatch620.2.2.1

theorem next623 : fastNext 6 [0, 4, 1, 3, 2, 7, 5, 6] = [[[0, 4], [1, 3], [2], [7], [5], [6]], [[0, 4], [1], [3], [2, 7], [5], [6]], [[0], [4], [1, 3], [2, 7], [5], [6]], [[0, 4], [1, 3], [2, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch620.2.2.2.1

theorem checked624 : fastSearch 6 12 [0, 1, 4, 3, 7, 5, 2, 6] = out624 :=
  of_decide_eq_true checkedBatch620.2.2.2.2

def out625 : List Schedule := []

def out627 : List Schedule := []

def out628 : List Schedule := []

def out629 : List Schedule := []

private theorem checkedBatch625 :
    (decide (fastSearch 6 12 [4, 1, 0, 3, 7, 5, 2, 6] = out625) = true) ∧
    (decide (fastNext 6 [0, 1, 4, 3, 2, 5, 7, 6] = [[[0, 1, 4], [3], [2], [5], [7], [6]],
      [[0, 1], [4], [3], [2, 5], [7], [6]],
      [[0], [1, 4], [3], [2, 5], [7], [6]],
      [[0, 1], [4], [3], [2], [5, 7], [6]],
      [[0], [1, 4], [3], [2], [5, 7], [6]],
      [[0], [1], [4], [3], [2, 5, 7], [6]],
      [[0, 1, 4], [3], [2, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 13 [0, 4, 3, 2, 1, 5, 7, 6] = out627) = true) ∧
    (decide (fastSearch 6 13 [4, 3, 2, 1, 0, 5, 7, 6] = out628) = true) ∧
    (decide (fastSearch 6 10 [3, 5, 1, 2, 0, 4, 7, 6] = out629) = true) := by decide +kernel

theorem checked625 : fastSearch 6 12 [4, 1, 0, 3, 7, 5, 2, 6] = out625 :=
  of_decide_eq_true checkedBatch625.1

theorem next626 : fastNext 6 [0, 1, 4, 3, 2, 5, 7, 6] = [[[0, 1, 4], [3], [2], [5], [7], [6]], [[0, 1], [4], [3], [2, 5], [7], [6]], [[0], [1, 4], [3], [2, 5], [7], [6]], [[0, 1], [4], [3], [2], [5, 7], [6]], [[0], [1, 4], [3], [2], [5, 7], [6]], [[0], [1], [4], [3], [2, 5, 7], [6]], [[0, 1, 4], [3], [2, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch625.2.1

theorem checked627 : fastSearch 6 13 [0, 4, 3, 2, 1, 5, 7, 6] = out627 :=
  of_decide_eq_true checkedBatch625.2.2.1

theorem checked628 : fastSearch 6 13 [4, 3, 2, 1, 0, 5, 7, 6] = out628 :=
  of_decide_eq_true checkedBatch625.2.2.2.1

theorem checked629 : fastSearch 6 10 [3, 5, 1, 2, 0, 4, 7, 6] = out629 :=
  of_decide_eq_true checkedBatch625.2.2.2.2

def out630 : List Schedule := []

def out631 : List Schedule := []

def out632 : List Schedule := []

def out633 : List Schedule := []

private theorem checkedBatch630 :
    (decide (fastSearch 6 10 [3, 5, 1, 0, 4, 2, 7, 6] = out630) = true) ∧
    (decide (fastSearch 6 10 [3, 1, 5, 4, 2, 0, 7, 6] = out631) = true) ∧
    (decide (fastSearch 6 10 [3, 5, 1, 0, 2, 7, 4, 6] = out632) = true) ∧
    (decide (fastSearch 6 10 [3, 1, 5, 0, 7, 4, 2, 6] = out633) = true) ∧
    (decide (fastNext 6 [3, 1, 5, 0, 2, 4, 7, 6] = [[[3], [1, 5], [0, 2], [4], [7], [6]],
      [[3], [1, 5], [0], [2, 4], [7], [6]],
      [[3], [1], [5], [0, 2, 4], [7], [6]],
      [[3], [1, 5], [0], [2], [4, 7], [6]],
      [[3], [1], [5], [0, 2], [4, 7], [6]],
      [[3], [1], [5], [0], [2, 4, 7], [6]]]) = true) := by decide +kernel

theorem checked630 : fastSearch 6 10 [3, 5, 1, 0, 4, 2, 7, 6] = out630 :=
  of_decide_eq_true checkedBatch630.1

theorem checked631 : fastSearch 6 10 [3, 1, 5, 4, 2, 0, 7, 6] = out631 :=
  of_decide_eq_true checkedBatch630.2.1

theorem checked632 : fastSearch 6 10 [3, 5, 1, 0, 2, 7, 4, 6] = out632 :=
  of_decide_eq_true checkedBatch630.2.2.1

theorem checked633 : fastSearch 6 10 [3, 1, 5, 0, 7, 4, 2, 6] = out633 :=
  of_decide_eq_true checkedBatch630.2.2.2.1

theorem next634 : fastNext 6 [3, 1, 5, 0, 2, 4, 7, 6] = [[[3], [1, 5], [0, 2], [4], [7], [6]], [[3], [1, 5], [0], [2, 4], [7], [6]], [[3], [1], [5], [0, 2, 4], [7], [6]], [[3], [1, 5], [0], [2], [4, 7], [6]], [[3], [1], [5], [0, 2], [4, 7], [6]], [[3], [1], [5], [0], [2, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch630.2.2.2.2

def out635 : List Schedule := []

def out636 : List Schedule := []

def out637 : List Schedule := []

def out638 : List Schedule := []

def out639 : List Schedule := []

private theorem checkedBatch635 :
    (decide (fastSearch 6 11 [3, 1, 0, 5, 4, 2, 7, 6] = out635) = true) ∧
    (decide (fastSearch 6 10 [5, 3, 1, 0, 4, 2, 7, 6] = out636) = true) ∧
    (decide (fastSearch 6 10 [3, 1, 5, 4, 0, 2, 7, 6] = out637) = true) ∧
    (decide (fastSearch 6 10 [1, 5, 3, 4, 0, 2, 7, 6] = out638) = true) ∧
    (decide (fastSearch 6 10 [3, 1, 5, 0, 4, 7, 2, 6] = out639) = true) := by decide +kernel

theorem checked635 : fastSearch 6 11 [3, 1, 0, 5, 4, 2, 7, 6] = out635 :=
  of_decide_eq_true checkedBatch635.1

theorem checked636 : fastSearch 6 10 [5, 3, 1, 0, 4, 2, 7, 6] = out636 :=
  of_decide_eq_true checkedBatch635.2.1

theorem checked637 : fastSearch 6 10 [3, 1, 5, 4, 0, 2, 7, 6] = out637 :=
  of_decide_eq_true checkedBatch635.2.2.1

theorem checked638 : fastSearch 6 10 [1, 5, 3, 4, 0, 2, 7, 6] = out638 :=
  of_decide_eq_true checkedBatch635.2.2.2.1

theorem checked639 : fastSearch 6 10 [3, 1, 5, 0, 4, 7, 2, 6] = out639 :=
  of_decide_eq_true checkedBatch635.2.2.2.2

end MarkedDeterminantCoverage6
