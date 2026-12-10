/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction28
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction28.next560
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out561 : List Schedule := []

def out562 : List Schedule := []

def out563 : List Schedule := []

def out564 : List Schedule := []

private theorem checkedBatch560 :
    (decide (fastNext 2 [0, 1, 2, 5, 3, 7, 4, 6] = [[[0], [1, 2, 5], [3], [7], [4], [6]],
      [[0, 1], [2], [5], [3, 7], [4], [6]],
      [[0, 1, 2, 5], [3, 7], [4], [6]],
      [[0, 1], [2], [5], [3], [7], [4, 6]],
      [[0, 1, 2, 5], [3], [7], [4, 6]],
      [[0], [1], [2], [5], [3, 7], [4, 6]],
      [[0, 1, 2], [5], [3, 7], [4, 6]],
      [[0, 1], [2, 5], [3, 7], [4, 6]],
      [[0], [1, 2, 5], [3, 7], [4, 6]],
      [[0, 1, 2, 5], [3, 7], [4, 6]]]) = true) ∧
    (decide (fastSearch 2 10 [2, 5, 1, 7, 0, 3, 4, 6] = out561) = true) ∧
    (decide (fastSearch 2 10 [2, 5, 1, 0, 7, 4, 3, 6] = out562) = true) ∧
    (decide (fastSearch 2 10 [2, 1, 5, 7, 0, 4, 3, 6] = out563) = true) ∧
    (decide (fastSearch 2 10 [2, 5, 1, 0, 7, 3, 6, 4] = out564) = true) := by decide +kernel

theorem next560 : fastNext 2 [0, 1, 2, 5, 3, 7, 4, 6] = [[[0], [1, 2, 5], [3], [7], [4], [6]], [[0, 1], [2], [5], [3, 7], [4], [6]], [[0, 1, 2, 5], [3, 7], [4], [6]], [[0, 1], [2], [5], [3], [7], [4, 6]], [[0, 1, 2, 5], [3], [7], [4, 6]], [[0], [1], [2], [5], [3, 7], [4, 6]], [[0, 1, 2], [5], [3, 7], [4, 6]], [[0, 1], [2, 5], [3, 7], [4, 6]], [[0], [1, 2, 5], [3, 7], [4, 6]], [[0, 1, 2, 5], [3, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch560.1

theorem checked561 : fastSearch 2 10 [2, 5, 1, 7, 0, 3, 4, 6] = out561 :=
  of_decide_eq_true checkedBatch560.2.1

theorem checked562 : fastSearch 2 10 [2, 5, 1, 0, 7, 4, 3, 6] = out562 :=
  of_decide_eq_true checkedBatch560.2.2.1

theorem checked563 : fastSearch 2 10 [2, 1, 5, 7, 0, 4, 3, 6] = out563 :=
  of_decide_eq_true checkedBatch560.2.2.2.1

theorem checked564 : fastSearch 2 10 [2, 5, 1, 0, 7, 3, 6, 4] = out564 :=
  of_decide_eq_true checkedBatch560.2.2.2.2

def out565 : List Schedule := []

def out566 : List Schedule := []

def out567 : List Schedule := []

def out569 : List Schedule := []

private theorem checkedBatch565 :
    (decide (fastSearch 2 10 [2, 1, 5, 7, 0, 3, 6, 4] = out565) = true) ∧
    (decide (fastSearch 2 10 [2, 1, 5, 0, 7, 6, 4, 3] = out566) = true) ∧
    (decide (fastSearch 2 10 [2, 5, 1, 7, 0, 6, 4, 3] = out567) = true) ∧
    (decide (fastNext 2 [2, 1, 5, 0, 7, 3, 4, 6] = [[[2], [1, 5], [0, 7], [3], [4], [6]],
      [[2], [1, 5], [0], [7], [3, 4], [6]],
      [[2], [1], [5], [0, 7], [3, 4], [6]],
      [[2], [1, 5], [0], [7], [3], [4, 6]],
      [[2], [1], [5], [0, 7], [3], [4, 6]],
      [[2], [1], [5], [0], [7], [3, 4, 6]],
      [[2], [1, 5], [0, 7], [3, 4, 6]]]) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 5, 0, 3, 7, 6, 4] = out569) = true) := by decide +kernel

theorem checked565 : fastSearch 2 10 [2, 1, 5, 7, 0, 3, 6, 4] = out565 :=
  of_decide_eq_true checkedBatch565.1

theorem checked566 : fastSearch 2 10 [2, 1, 5, 0, 7, 6, 4, 3] = out566 :=
  of_decide_eq_true checkedBatch565.2.1

theorem checked567 : fastSearch 2 10 [2, 5, 1, 7, 0, 6, 4, 3] = out567 :=
  of_decide_eq_true checkedBatch565.2.2.1

theorem next568 : fastNext 2 [2, 1, 5, 0, 7, 3, 4, 6] = [[[2], [1, 5], [0, 7], [3], [4], [6]], [[2], [1, 5], [0], [7], [3, 4], [6]], [[2], [1], [5], [0, 7], [3, 4], [6]], [[2], [1, 5], [0], [7], [3], [4, 6]], [[2], [1], [5], [0, 7], [3], [4, 6]], [[2], [1], [5], [0], [7], [3, 4, 6]], [[2], [1, 5], [0, 7], [3, 4, 6]]] :=
  of_decide_eq_true checkedBatch565.2.2.2.1

theorem checked569 : fastSearch 2 11 [2, 1, 5, 0, 3, 7, 6, 4] = out569 :=
  of_decide_eq_true checkedBatch565.2.2.2.2

def out571 : List Schedule := []

def out572 : List Schedule := [[[[0, 5], [3], [2], [1, 7], [4], [6]], [[5], [0], [3], [2, 7], [1, 4, 6]], [[5], [0, 3, 7], [2, 6], [4], [1]], [[5, 7], [3], [0, 6], [2], [4], [1]], [[7], [5], [3], [6], [0, 2, 4], [1]], [[7], [5], [3, 6], [4], [2], [0, 1]], [[7], [5, 6], [3, 4], [2], [1], [0]]]]

def out573 : List Schedule := []

private theorem checkedBatch570 :
    (decide (fastNext 2 [2, 1, 0, 5, 3, 7, 4, 6] = [[[2], [1], [0, 5], [3, 7], [4], [6]],
      [[2], [1], [0, 5], [3], [7], [4, 6]],
      [[2], [1], [0], [5], [3, 7], [4, 6]]]) = true) ∧
    (decide (fastSearch 2 12 [1, 0, 5, 3, 2, 7, 4, 6] = out571) = true) ∧
    (decide (fastSearch 2 12 [0, 5, 3, 2, 1, 7, 4, 6] = out572) = true) ∧
    (decide (fastSearch 2 12 [5, 3, 2, 1, 0, 7, 4, 6] = out573) = true) ∧
    (decide (fastNext 2 [0, 1, 2, 3, 5, 4, 7, 6] = [[[0], [1, 2, 3], [5], [4], [7], [6]],
      [[0, 1], [2], [3, 5], [4], [7], [6]],
      [[0, 1, 2, 3, 5], [4], [7], [6]],
      [[0, 1], [2], [3], [5], [4, 7], [6]],
      [[0, 1, 2, 3], [5], [4, 7], [6]],
      [[0], [1], [2], [3, 5], [4, 7], [6]],
      [[0, 1, 2], [3, 5], [4, 7], [6]],
      [[0, 1], [2, 3, 5], [4, 7], [6]],
      [[0], [1, 2, 3, 5], [4, 7], [6]],
      [[0, 1, 2, 3, 5], [4, 7], [6]]]) = true) := by decide +kernel

theorem next570 : fastNext 2 [2, 1, 0, 5, 3, 7, 4, 6] = [[[2], [1], [0, 5], [3, 7], [4], [6]], [[2], [1], [0, 5], [3], [7], [4, 6]], [[2], [1], [0], [5], [3, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch570.1

theorem checked571 : fastSearch 2 12 [1, 0, 5, 3, 2, 7, 4, 6] = out571 :=
  of_decide_eq_true checkedBatch570.2.1

theorem checked572 : fastSearch 2 12 [0, 5, 3, 2, 1, 7, 4, 6] = out572 :=
  of_decide_eq_true checkedBatch570.2.2.1

theorem checked573 : fastSearch 2 12 [5, 3, 2, 1, 0, 7, 4, 6] = out573 :=
  of_decide_eq_true checkedBatch570.2.2.2.1

theorem next574 : fastNext 2 [0, 1, 2, 3, 5, 4, 7, 6] = [[[0], [1, 2, 3], [5], [4], [7], [6]], [[0, 1], [2], [3, 5], [4], [7], [6]], [[0, 1, 2, 3, 5], [4], [7], [6]], [[0, 1], [2], [3], [5], [4, 7], [6]], [[0, 1, 2, 3], [5], [4, 7], [6]], [[0], [1], [2], [3, 5], [4, 7], [6]], [[0, 1, 2], [3, 5], [4, 7], [6]], [[0, 1], [2, 3, 5], [4, 7], [6]], [[0], [1, 2, 3, 5], [4, 7], [6]], [[0, 1, 2, 3, 5], [4, 7], [6]]] :=
  of_decide_eq_true checkedBatch570.2.2.2.2

def out575 : List Schedule := []

def out576 : List Schedule := []

def out577 : List Schedule := []

def out579 : List Schedule := []

private theorem checkedBatch575 :
    (decide (fastSearch 2 11 [2, 5, 1, 3, 4, 0, 7, 6] = out575) = true) ∧
    (decide (fastSearch 2 11 [2, 5, 1, 3, 0, 7, 4, 6] = out576) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 5, 3, 7, 4, 0, 6] = out577) = true) ∧
    (decide (fastNext 2 [2, 1, 5, 3, 0, 4, 7, 6] = [[[2], [1, 5], [3], [0, 4], [7], [6]],
      [[2], [1, 5], [3], [0], [4, 7], [6]],
      [[2], [1], [5], [3], [0, 4, 7], [6]]]) = true) ∧
    (decide (fastSearch 2 10 [2, 3, 5, 1, 7, 0, 4, 6] = out579) = true) := by decide +kernel

theorem checked575 : fastSearch 2 11 [2, 5, 1, 3, 4, 0, 7, 6] = out575 :=
  of_decide_eq_true checkedBatch575.1

theorem checked576 : fastSearch 2 11 [2, 5, 1, 3, 0, 7, 4, 6] = out576 :=
  of_decide_eq_true checkedBatch575.2.1

theorem checked577 : fastSearch 2 11 [2, 1, 5, 3, 7, 4, 0, 6] = out577 :=
  of_decide_eq_true checkedBatch575.2.2.1

theorem next578 : fastNext 2 [2, 1, 5, 3, 0, 4, 7, 6] = [[[2], [1, 5], [3], [0, 4], [7], [6]], [[2], [1, 5], [3], [0], [4, 7], [6]], [[2], [1], [5], [3], [0, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch575.2.2.2.1

theorem checked579 : fastSearch 2 10 [2, 3, 5, 1, 7, 0, 4, 6] = out579 :=
  of_decide_eq_true checkedBatch575.2.2.2.2

end MarkedDeterminantCoverage2
