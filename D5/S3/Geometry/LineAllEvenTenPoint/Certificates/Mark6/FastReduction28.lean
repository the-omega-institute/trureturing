/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction28
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction28.next560
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out561 : List Schedule := []

def out562 : List Schedule := []

def out563 : List Schedule := []

def out564 : List Schedule := []

private theorem checkedBatch560 :
    (decide (fastNext 6 [3, 0, 2, 1, 4, 7, 5, 6] = [[[3], [0, 2], [1, 4], [7], [5], [6]],
      [[3], [0, 2], [1], [4, 7], [5], [6]],
      [[3], [0], [2], [1, 4, 7], [5], [6]],
      [[3], [0], [2], [1, 4, 7], [5, 6]]]) = true) ∧
    (decide (fastSearch 6 11 [3, 0, 2, 4, 7, 1, 5, 6] = out561) = true) ∧
    (decide (fastSearch 6 10 [4, 3, 0, 2, 7, 1, 5, 6] = out562) = true) ∧
    (decide (fastSearch 6 10 [3, 0, 4, 7, 2, 1, 5, 6] = out563) = true) ∧
    (decide (fastSearch 6 10 [0, 4, 3, 7, 2, 1, 5, 6] = out564) = true) := by decide +kernel

theorem next560 : fastNext 6 [3, 0, 2, 1, 4, 7, 5, 6] = [[[3], [0, 2], [1, 4], [7], [5], [6]], [[3], [0, 2], [1], [4, 7], [5], [6]], [[3], [0], [2], [1, 4, 7], [5], [6]], [[3], [0], [2], [1, 4, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch560.1

theorem checked561 : fastSearch 6 11 [3, 0, 2, 4, 7, 1, 5, 6] = out561 :=
  of_decide_eq_true checkedBatch560.2.1

theorem checked562 : fastSearch 6 10 [4, 3, 0, 2, 7, 1, 5, 6] = out562 :=
  of_decide_eq_true checkedBatch560.2.2.1

theorem checked563 : fastSearch 6 10 [3, 0, 4, 7, 2, 1, 5, 6] = out563 :=
  of_decide_eq_true checkedBatch560.2.2.2.1

theorem checked564 : fastSearch 6 10 [0, 4, 3, 7, 2, 1, 5, 6] = out564 :=
  of_decide_eq_true checkedBatch560.2.2.2.2

def out565 : List Schedule := []

def out566 : List Schedule := []

def out567 : List Schedule := []

def out568 : List Schedule := []

def out569 : List Schedule := []

private theorem checkedBatch565 :
    (decide (fastSearch 6 10 [3, 0, 4, 2, 7, 5, 1, 6] = out565) = true) ∧
    (decide (fastSearch 6 10 [0, 4, 3, 2, 7, 5, 1, 6] = out566) = true) ∧
    (decide (fastSearch 6 10 [0, 3, 4, 7, 2, 5, 1, 6] = out567) = true) ∧
    (decide (fastSearch 6 10 [4, 3, 0, 7, 2, 5, 1, 6] = out568) = true) ∧
    (decide (fastSearch 6 10 [4, 3, 0, 2, 7, 1, 6, 5] = out569) = true) := by decide +kernel

theorem checked565 : fastSearch 6 10 [3, 0, 4, 2, 7, 5, 1, 6] = out565 :=
  of_decide_eq_true checkedBatch565.1

theorem checked566 : fastSearch 6 10 [0, 4, 3, 2, 7, 5, 1, 6] = out566 :=
  of_decide_eq_true checkedBatch565.2.1

theorem checked567 : fastSearch 6 10 [0, 3, 4, 7, 2, 5, 1, 6] = out567 :=
  of_decide_eq_true checkedBatch565.2.2.1

theorem checked568 : fastSearch 6 10 [4, 3, 0, 7, 2, 5, 1, 6] = out568 :=
  of_decide_eq_true checkedBatch565.2.2.2.1

theorem checked569 : fastSearch 6 10 [4, 3, 0, 2, 7, 1, 6, 5] = out569 :=
  of_decide_eq_true checkedBatch565.2.2.2.2

def out570 : List Schedule := []

def out571 : List Schedule := []

def out572 : List Schedule := []

def out573 : List Schedule := []

private theorem checkedBatch570 :
    (decide (fastSearch 6 10 [4, 3, 0, 2, 7, 6, 5, 1] = out570) = true) ∧
    (decide (fastSearch 6 10 [3, 0, 4, 7, 2, 6, 5, 1] = out571) = true) ∧
    (decide (fastSearch 6 10 [0, 4, 3, 7, 2, 6, 5, 1] = out572) = true) ∧
    (decide (fastSearch 6 10 [4, 3, 0, 7, 2, 6, 5, 1] = out573) = true) ∧
    (decide (fastNext 6 [0, 3, 4, 2, 7, 1, 5, 6] = [[[0, 3, 4], [2], [7], [1], [5], [6]],
      [[0, 3], [4], [2, 7], [1], [5], [6]],
      [[0], [3, 4], [2, 7], [1], [5], [6]],
      [[0, 3], [4], [2], [7], [1, 5], [6]],
      [[0], [3, 4], [2], [7], [1, 5], [6]],
      [[0], [3], [4], [2, 7], [1, 5], [6]],
      [[0, 3, 4], [2, 7], [1, 5], [6]],
      [[0, 3, 4], [2], [7], [1], [5, 6]],
      [[0, 3, 4], [2], [7], [1, 5, 6]],
      [[0, 3], [4], [2, 7], [1, 5, 6]],
      [[0], [3, 4], [2, 7], [1, 5, 6]],
      [[0, 3, 4], [2, 7], [1, 5, 6]]]) = true) := by decide +kernel

theorem checked570 : fastSearch 6 10 [4, 3, 0, 2, 7, 6, 5, 1] = out570 :=
  of_decide_eq_true checkedBatch570.1

theorem checked571 : fastSearch 6 10 [3, 0, 4, 7, 2, 6, 5, 1] = out571 :=
  of_decide_eq_true checkedBatch570.2.1

theorem checked572 : fastSearch 6 10 [0, 4, 3, 7, 2, 6, 5, 1] = out572 :=
  of_decide_eq_true checkedBatch570.2.2.1

theorem checked573 : fastSearch 6 10 [4, 3, 0, 7, 2, 6, 5, 1] = out573 :=
  of_decide_eq_true checkedBatch570.2.2.2.1

theorem next574 : fastNext 6 [0, 3, 4, 2, 7, 1, 5, 6] = [[[0, 3, 4], [2], [7], [1], [5], [6]], [[0, 3], [4], [2, 7], [1], [5], [6]], [[0], [3, 4], [2, 7], [1], [5], [6]], [[0, 3], [4], [2], [7], [1, 5], [6]], [[0], [3, 4], [2], [7], [1, 5], [6]], [[0], [3], [4], [2, 7], [1, 5], [6]], [[0, 3, 4], [2, 7], [1, 5], [6]], [[0, 3, 4], [2], [7], [1], [5, 6]], [[0, 3, 4], [2], [7], [1, 5, 6]], [[0, 3], [4], [2, 7], [1, 5, 6]], [[0], [3, 4], [2, 7], [1, 5, 6]], [[0, 3, 4], [2, 7], [1, 5, 6]]] :=
  of_decide_eq_true checkedBatch570.2.2.2.2

def out575 : List Schedule := []

def out577 : List Schedule := []

def out579 : List Schedule := []

private theorem checkedBatch575 :
    (decide (fastSearch 6 11 [3, 0, 4, 2, 7, 1, 6, 5] = out575) = true) ∧
    (decide (fastNext 6 [0, 3, 2, 4, 1, 7, 5, 6] = [[[0, 3], [2, 4], [1], [7], [5], [6]],
      [[0, 3], [2], [4], [1, 7], [5], [6]],
      [[0], [3], [2, 4], [1, 7], [5], [6]],
      [[0, 3], [2, 4], [1, 7], [5, 6]]]) = true) ∧
    (decide (fastSearch 6 12 [0, 3, 2, 1, 7, 5, 4, 6] = out577) = true) ∧
    (decide (fastNext 6 [0, 3, 2, 1, 4, 5, 7, 6] = [[[0, 3], [2], [1, 4], [5], [7], [6]],
      [[0, 3], [2], [1], [4, 5], [7], [6]],
      [[0], [3], [2], [1, 4, 5], [7], [6]],
      [[0, 3], [2], [1], [4], [5, 7], [6]],
      [[0], [3], [2], [1, 4], [5, 7], [6]],
      [[0], [3], [2], [1], [4, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 13 [3, 2, 1, 0, 4, 5, 7, 6] = out579) = true) := by decide +kernel

theorem checked575 : fastSearch 6 11 [3, 0, 4, 2, 7, 1, 6, 5] = out575 :=
  of_decide_eq_true checkedBatch575.1

theorem next576 : fastNext 6 [0, 3, 2, 4, 1, 7, 5, 6] = [[[0, 3], [2, 4], [1], [7], [5], [6]], [[0, 3], [2], [4], [1, 7], [5], [6]], [[0], [3], [2, 4], [1, 7], [5], [6]], [[0, 3], [2, 4], [1, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch575.2.1

theorem checked577 : fastSearch 6 12 [0, 3, 2, 1, 7, 5, 4, 6] = out577 :=
  of_decide_eq_true checkedBatch575.2.2.1

theorem next578 : fastNext 6 [0, 3, 2, 1, 4, 5, 7, 6] = [[[0, 3], [2], [1, 4], [5], [7], [6]], [[0, 3], [2], [1], [4, 5], [7], [6]], [[0], [3], [2], [1, 4, 5], [7], [6]], [[0, 3], [2], [1], [4], [5, 7], [6]], [[0], [3], [2], [1, 4], [5, 7], [6]], [[0], [3], [2], [1], [4, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch575.2.2.2.1

theorem checked579 : fastSearch 6 13 [3, 2, 1, 0, 4, 5, 7, 6] = out579 :=
  of_decide_eq_true checkedBatch575.2.2.2.2

end MarkedDeterminantCoverage6
