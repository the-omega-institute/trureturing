/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction31
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction31.checked620
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out620 : List Schedule := []

def out621 : List Schedule := []

def out622 : List Schedule := []

def out623 : List Schedule := []

def out624 : List Schedule := []

private theorem checkedBatch620 :
    (decide (fastSearch 5 10 [0, 4, 7, 2, 3, 1, 6, 5] = out620) = true) ∧
    (decide (fastSearch 5 10 [4, 0, 2, 7, 1, 6, 3, 5] = out621) = true) ∧
    (decide (fastSearch 5 10 [0, 4, 7, 2, 1, 6, 3, 5] = out622) = true) ∧
    (decide (fastSearch 5 10 [0, 4, 2, 7, 6, 3, 1, 5] = out623) = true) ∧
    (decide (fastSearch 5 10 [4, 0, 7, 2, 6, 3, 1, 5] = out624) = true) := by decide +kernel

theorem checked620 : fastSearch 5 10 [0, 4, 7, 2, 3, 1, 6, 5] = out620 :=
  of_decide_eq_true checkedBatch620.1

theorem checked621 : fastSearch 5 10 [4, 0, 2, 7, 1, 6, 3, 5] = out621 :=
  of_decide_eq_true checkedBatch620.2.1

theorem checked622 : fastSearch 5 10 [0, 4, 7, 2, 1, 6, 3, 5] = out622 :=
  of_decide_eq_true checkedBatch620.2.2.1

theorem checked623 : fastSearch 5 10 [0, 4, 2, 7, 6, 3, 1, 5] = out623 :=
  of_decide_eq_true checkedBatch620.2.2.2.1

theorem checked624 : fastSearch 5 10 [4, 0, 7, 2, 6, 3, 1, 5] = out624 :=
  of_decide_eq_true checkedBatch620.2.2.2.2

def out626 : List Schedule := []

def out627 : List Schedule := []

def out628 : List Schedule := []

def out629 : List Schedule := []

private theorem checkedBatch625 :
    (decide (fastNext 5 [0, 4, 2, 7, 1, 3, 6, 5] = [[[0, 4], [2, 7], [1], [3], [6], [5]],
      [[0, 4], [2], [7], [1, 3], [6], [5]],
      [[0], [4], [2, 7], [1, 3], [6], [5]],
      [[0, 4], [2], [7], [1], [3, 6], [5]],
      [[0], [4], [2, 7], [1], [3, 6], [5]],
      [[0], [4], [2], [7], [1, 3, 6], [5]],
      [[0, 4], [2, 7], [1, 3, 6], [5]]]) = true) ∧
    (decide (fastSearch 5 11 [0, 4, 2, 1, 7, 6, 3, 5] = out626) = true) ∧
    (decide (fastSearch 5 10 [4, 2, 0, 7, 1, 6, 3, 5] = out627) = true) ∧
    (decide (fastSearch 5 10 [0, 7, 4, 2, 1, 6, 3, 5] = out628) = true) ∧
    (decide (fastSearch 5 10 [2, 0, 4, 7, 6, 1, 3, 5] = out629) = true) := by decide +kernel

theorem next625 : fastNext 5 [0, 4, 2, 7, 1, 3, 6, 5] = [[[0, 4], [2, 7], [1], [3], [6], [5]], [[0, 4], [2], [7], [1, 3], [6], [5]], [[0], [4], [2, 7], [1, 3], [6], [5]], [[0, 4], [2], [7], [1], [3, 6], [5]], [[0], [4], [2, 7], [1], [3, 6], [5]], [[0], [4], [2], [7], [1, 3, 6], [5]], [[0, 4], [2, 7], [1, 3, 6], [5]]] :=
  of_decide_eq_true checkedBatch625.1

theorem checked626 : fastSearch 5 11 [0, 4, 2, 1, 7, 6, 3, 5] = out626 :=
  of_decide_eq_true checkedBatch625.2.1

theorem checked627 : fastSearch 5 10 [4, 2, 0, 7, 1, 6, 3, 5] = out627 :=
  of_decide_eq_true checkedBatch625.2.2.1

theorem checked628 : fastSearch 5 10 [0, 7, 4, 2, 1, 6, 3, 5] = out628 :=
  of_decide_eq_true checkedBatch625.2.2.2.1

theorem checked629 : fastSearch 5 10 [2, 0, 4, 7, 6, 1, 3, 5] = out629 :=
  of_decide_eq_true checkedBatch625.2.2.2.2

def out630 : List Schedule := []

def out631 : List Schedule := []

def out632 : List Schedule := []

def out633 : List Schedule := []

def out634 : List Schedule := []

private theorem checkedBatch630 :
    (decide (fastSearch 5 10 [0, 4, 2, 7, 6, 1, 3, 5] = out630) = true) ∧
    (decide (fastSearch 5 10 [0, 2, 7, 4, 6, 1, 3, 5] = out631) = true) ∧
    (decide (fastSearch 5 10 [4, 2, 0, 7, 1, 6, 5, 3] = out632) = true) ∧
    (decide (fastSearch 5 10 [0, 7, 4, 2, 1, 6, 5, 3] = out633) = true) ∧
    (decide (fastSearch 5 10 [7, 4, 2, 0, 1, 6, 5, 3] = out634) = true) := by decide +kernel

theorem checked630 : fastSearch 5 10 [0, 4, 2, 7, 6, 1, 3, 5] = out630 :=
  of_decide_eq_true checkedBatch630.1

theorem checked631 : fastSearch 5 10 [0, 2, 7, 4, 6, 1, 3, 5] = out631 :=
  of_decide_eq_true checkedBatch630.2.1

theorem checked632 : fastSearch 5 10 [4, 2, 0, 7, 1, 6, 5, 3] = out632 :=
  of_decide_eq_true checkedBatch630.2.2.1

theorem checked633 : fastSearch 5 10 [0, 7, 4, 2, 1, 6, 5, 3] = out633 :=
  of_decide_eq_true checkedBatch630.2.2.2.1

theorem checked634 : fastSearch 5 10 [7, 4, 2, 0, 1, 6, 5, 3] = out634 :=
  of_decide_eq_true checkedBatch630.2.2.2.2

def out635 : List Schedule := []

def out636 : List Schedule := []

def out638 : List Schedule := []

private theorem checkedBatch635 :
    (decide (fastSearch 5 10 [2, 0, 7, 4, 6, 1, 5, 3] = out635) = true) ∧
    (decide (fastSearch 5 10 [7, 4, 2, 0, 6, 1, 5, 3] = out636) = true) ∧
    (decide (fastNext 5 [0, 2, 4, 7, 1, 6, 3, 5] = [[[0, 2, 4], [7], [1], [6], [3], [5]],
      [[0, 2], [4, 7], [1], [6], [3], [5]],
      [[0], [2, 4, 7], [1], [6], [3], [5]],
      [[0, 2], [4], [7], [1, 6], [3], [5]],
      [[0], [2, 4], [7], [1, 6], [3], [5]],
      [[0], [2], [4, 7], [1, 6], [3], [5]],
      [[0, 2, 4], [7], [1], [6], [3, 5]],
      [[0], [2, 4, 7], [1], [6], [3, 5]],
      [[0, 2, 4, 7], [1], [6], [3, 5]],
      [[0, 2], [4, 7], [1, 6], [3, 5]],
      [[0, 2, 4, 7], [1, 6], [3, 5]]]) = true) ∧
    (decide (fastSearch 5 11 [4, 2, 0, 7, 1, 6, 3, 5] = out638) = true) ∧
    (decide (fastNext 5 [0, 2, 4, 1, 7, 3, 6, 5] = [[[0, 2, 4], [1], [7], [3], [6], [5]],
      [[0, 2], [4], [1, 7], [3], [6], [5]],
      [[0], [2, 4], [1, 7], [3], [6], [5]],
      [[0, 2], [4], [1], [7], [3, 6], [5]],
      [[0], [2, 4], [1], [7], [3, 6], [5]],
      [[0], [2], [4], [1, 7], [3, 6], [5]],
      [[0, 2, 4], [1, 7], [3, 6], [5]]]) = true) := by decide +kernel

theorem checked635 : fastSearch 5 10 [2, 0, 7, 4, 6, 1, 5, 3] = out635 :=
  of_decide_eq_true checkedBatch635.1

theorem checked636 : fastSearch 5 10 [7, 4, 2, 0, 6, 1, 5, 3] = out636 :=
  of_decide_eq_true checkedBatch635.2.1

theorem next637 : fastNext 5 [0, 2, 4, 7, 1, 6, 3, 5] = [[[0, 2, 4], [7], [1], [6], [3], [5]], [[0, 2], [4, 7], [1], [6], [3], [5]], [[0], [2, 4, 7], [1], [6], [3], [5]], [[0, 2], [4], [7], [1, 6], [3], [5]], [[0], [2, 4], [7], [1, 6], [3], [5]], [[0], [2], [4, 7], [1, 6], [3], [5]], [[0, 2, 4], [7], [1], [6], [3, 5]], [[0], [2, 4, 7], [1], [6], [3, 5]], [[0, 2, 4, 7], [1], [6], [3, 5]], [[0, 2], [4, 7], [1, 6], [3, 5]], [[0, 2, 4, 7], [1, 6], [3, 5]]] :=
  of_decide_eq_true checkedBatch635.2.2.1

theorem checked638 : fastSearch 5 11 [4, 2, 0, 7, 1, 6, 3, 5] = out638 :=
  of_decide_eq_true checkedBatch635.2.2.2.1

theorem next639 : fastNext 5 [0, 2, 4, 1, 7, 3, 6, 5] = [[[0, 2, 4], [1], [7], [3], [6], [5]], [[0, 2], [4], [1, 7], [3], [6], [5]], [[0], [2, 4], [1, 7], [3], [6], [5]], [[0, 2], [4], [1], [7], [3, 6], [5]], [[0], [2, 4], [1], [7], [3, 6], [5]], [[0], [2], [4], [1, 7], [3, 6], [5]], [[0, 2, 4], [1, 7], [3, 6], [5]]] :=
  of_decide_eq_true checkedBatch635.2.2.2.2

end MarkedDeterminantCoverage5
