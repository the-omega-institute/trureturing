/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction31
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction31.checked620
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out620 : List Schedule := []

def out621 : List Schedule := []

def out622 : List Schedule := []

def out623 : List Schedule := []

def out624 : List Schedule := []

private theorem checkedBatch620 :
    (decide (fastSearch 2 13 [1, 0, 5, 4, 3, 2, 7, 6] = out620) = true) ∧
    (decide (fastSearch 2 13 [0, 5, 4, 3, 2, 1, 7, 6] = out621) = true) ∧
    (decide (fastSearch 2 13 [5, 4, 3, 2, 1, 0, 7, 6] = out622) = true) ∧
    (decide (fastSearch 2 12 [4, 3, 2, 1, 0, 7, 6, 5] = out623) = true) ∧
    (decide (fastSearch 2 11 [1, 3, 2, 0, 7, 4, 6, 5] = out624) = true) := by decide +kernel

theorem checked620 : fastSearch 2 13 [1, 0, 5, 4, 3, 2, 7, 6] = out620 :=
  of_decide_eq_true checkedBatch620.1

theorem checked621 : fastSearch 2 13 [0, 5, 4, 3, 2, 1, 7, 6] = out621 :=
  of_decide_eq_true checkedBatch620.2.1

theorem checked622 : fastSearch 2 13 [5, 4, 3, 2, 1, 0, 7, 6] = out622 :=
  of_decide_eq_true checkedBatch620.2.2.1

theorem checked623 : fastSearch 2 12 [4, 3, 2, 1, 0, 7, 6, 5] = out623 :=
  of_decide_eq_true checkedBatch620.2.2.2.1

theorem checked624 : fastSearch 2 11 [1, 3, 2, 0, 7, 4, 6, 5] = out624 :=
  of_decide_eq_true checkedBatch620.2.2.2.2

def out625 : List Schedule := []

def out626 : List Schedule := []

def out628 : List Schedule := []

def out629 : List Schedule := []

private theorem checkedBatch625 :
    (decide (fastSearch 2 11 [1, 0, 2, 7, 3, 6, 4, 5] = out625) = true) ∧
    (decide (fastSearch 2 11 [1, 7, 3, 2, 0, 6, 4, 5] = out626) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 3, 7, 4, 6, 5] = [[[1], [0, 2, 3], [7], [4], [6], [5]],
      [[1], [0], [2], [3, 7], [4, 6], [5]],
      [[1], [0, 2, 3, 7], [4, 6], [5]]]) = true) ∧
    (decide (fastSearch 2 12 [3, 2, 1, 0, 7, 4, 6, 5] = out628) = true) ∧
    (decide (fastSearch 2 12 [0, 1, 2, 7, 4, 3, 6, 5] = out629) = true) := by decide +kernel

theorem checked625 : fastSearch 2 11 [1, 0, 2, 7, 3, 6, 4, 5] = out625 :=
  of_decide_eq_true checkedBatch625.1

theorem checked626 : fastSearch 2 11 [1, 7, 3, 2, 0, 6, 4, 5] = out626 :=
  of_decide_eq_true checkedBatch625.2.1

theorem next627 : fastNext 2 [1, 0, 2, 3, 7, 4, 6, 5] = [[[1], [0, 2, 3], [7], [4], [6], [5]], [[1], [0], [2], [3, 7], [4, 6], [5]], [[1], [0, 2, 3, 7], [4, 6], [5]]] :=
  of_decide_eq_true checkedBatch625.2.2.1

theorem checked628 : fastSearch 2 12 [3, 2, 1, 0, 7, 4, 6, 5] = out628 :=
  of_decide_eq_true checkedBatch625.2.2.2.1

theorem checked629 : fastSearch 2 12 [0, 1, 2, 7, 4, 3, 6, 5] = out629 :=
  of_decide_eq_true checkedBatch625.2.2.2.2

def out630 : List Schedule := []

def out631 : List Schedule := []

def out632 : List Schedule := []

def out633 : List Schedule := []

def out634 : List Schedule := []

private theorem checkedBatch630 :
    (decide (fastSearch 2 12 [0, 2, 1, 7, 4, 3, 6, 5] = out630) = true) ∧
    (decide (fastSearch 2 12 [2, 1, 0, 7, 4, 3, 6, 5] = out631) = true) ∧
    (decide (fastSearch 2 12 [1, 0, 7, 4, 3, 2, 6, 5] = out632) = true) ∧
    (decide (fastSearch 2 12 [0, 7, 4, 3, 2, 1, 6, 5] = out633) = true) ∧
    (decide (fastSearch 2 12 [7, 4, 3, 2, 1, 0, 6, 5] = out634) = true) := by decide +kernel

theorem checked630 : fastSearch 2 12 [0, 2, 1, 7, 4, 3, 6, 5] = out630 :=
  of_decide_eq_true checkedBatch630.1

theorem checked631 : fastSearch 2 12 [2, 1, 0, 7, 4, 3, 6, 5] = out631 :=
  of_decide_eq_true checkedBatch630.2.1

theorem checked632 : fastSearch 2 12 [1, 0, 7, 4, 3, 2, 6, 5] = out632 :=
  of_decide_eq_true checkedBatch630.2.2.1

theorem checked633 : fastSearch 2 12 [0, 7, 4, 3, 2, 1, 6, 5] = out633 :=
  of_decide_eq_true checkedBatch630.2.2.2.1

theorem checked634 : fastSearch 2 12 [7, 4, 3, 2, 1, 0, 6, 5] = out634 :=
  of_decide_eq_true checkedBatch630.2.2.2.2

def out636 : List Schedule := []

def out637 : List Schedule := []

def out638 : List Schedule := []

def out639 : List Schedule := []

private theorem checkedBatch635 :
    (decide (fastNext 2 [0, 1, 2, 3, 4, 7, 6, 5] = [[[0], [1, 2, 3], [4], [7], [6], [5]],
      [[0, 1], [2], [3, 4], [7], [6], [5]],
      [[0, 1, 2, 3, 4], [7], [6], [5]],
      [[0, 1], [2], [3], [4, 7], [6], [5]],
      [[0, 1, 2, 3], [4, 7], [6], [5]],
      [[0], [1], [2], [3, 4, 7], [6], [5]],
      [[0], [1, 2], [3, 4, 7], [6], [5]],
      [[0, 1, 2], [3, 4, 7], [6], [5]],
      [[0, 1], [2, 3, 4, 7], [6], [5]],
      [[0], [1, 2, 3, 4, 7], [6], [5]],
      [[0, 1, 2, 3, 4, 7], [6], [5]]]) = true) ∧
    (decide (fastSearch 2 12 [0, 2, 4, 3, 1, 7, 6, 5] = out636) = true) ∧
    (decide (fastSearch 2 12 [2, 0, 4, 3, 1, 7, 6, 5] = out637) = true) ∧
    (decide (fastSearch 2 12 [0, 2, 3, 1, 7, 4, 6, 5] = out638) = true) ∧
    (decide (fastSearch 2 11 [2, 7, 1, 0, 4, 3, 6, 5] = out639) = true) := by decide +kernel

theorem next635 : fastNext 2 [0, 1, 2, 3, 4, 7, 6, 5] = [[[0], [1, 2, 3], [4], [7], [6], [5]], [[0, 1], [2], [3, 4], [7], [6], [5]], [[0, 1, 2, 3, 4], [7], [6], [5]], [[0, 1], [2], [3], [4, 7], [6], [5]], [[0, 1, 2, 3], [4, 7], [6], [5]], [[0], [1], [2], [3, 4, 7], [6], [5]], [[0], [1, 2], [3, 4, 7], [6], [5]], [[0, 1, 2], [3, 4, 7], [6], [5]], [[0, 1], [2, 3, 4, 7], [6], [5]], [[0], [1, 2, 3, 4, 7], [6], [5]], [[0, 1, 2, 3, 4, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch635.1

theorem checked636 : fastSearch 2 12 [0, 2, 4, 3, 1, 7, 6, 5] = out636 :=
  of_decide_eq_true checkedBatch635.2.1

theorem checked637 : fastSearch 2 12 [2, 0, 4, 3, 1, 7, 6, 5] = out637 :=
  of_decide_eq_true checkedBatch635.2.2.1

theorem checked638 : fastSearch 2 12 [0, 2, 3, 1, 7, 4, 6, 5] = out638 :=
  of_decide_eq_true checkedBatch635.2.2.2.1

theorem checked639 : fastSearch 2 11 [2, 7, 1, 0, 4, 3, 6, 5] = out639 :=
  of_decide_eq_true checkedBatch635.2.2.2.2

end MarkedDeterminantCoverage2
