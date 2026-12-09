/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction28
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction28.checked560
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out560 : List Schedule := []

def out562 : List Schedule := []

def out563 : List Schedule := []

def out564 : List Schedule := []

private theorem checkedBatch560 :
    (decide (fastSearch 5 12 [2, 1, 0, 7, 4, 3, 6, 5] = out560) = true) ∧
    (decide (fastNext 5 [2, 1, 0, 3, 4, 7, 6, 5] = [[[2], [1], [0, 3, 4], [7], [6], [5]],
      [[2], [1], [0, 3], [4, 7], [6], [5]],
      [[2], [1], [0], [3, 4, 7], [6], [5]]]) = true) ∧
    (decide (fastSearch 5 11 [3, 1, 2, 0, 7, 4, 6, 5] = out562) = true) ∧
    (decide (fastSearch 5 11 [3, 1, 0, 7, 2, 4, 6, 5] = out563) = true) ∧
    (decide (fastSearch 5 11 [1, 3, 7, 2, 0, 4, 6, 5] = out564) = true) := by decide +kernel

theorem checked560 : fastSearch 5 12 [2, 1, 0, 7, 4, 3, 6, 5] = out560 :=
  of_decide_eq_true checkedBatch560.1

theorem next561 : fastNext 5 [2, 1, 0, 3, 4, 7, 6, 5] = [[[2], [1], [0, 3, 4], [7], [6], [5]], [[2], [1], [0, 3], [4, 7], [6], [5]], [[2], [1], [0], [3, 4, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch560.2.1

theorem checked562 : fastSearch 5 11 [3, 1, 2, 0, 7, 4, 6, 5] = out562 :=
  of_decide_eq_true checkedBatch560.2.2.1

theorem checked563 : fastSearch 5 11 [3, 1, 0, 7, 2, 4, 6, 5] = out563 :=
  of_decide_eq_true checkedBatch560.2.2.2.1

theorem checked564 : fastSearch 5 11 [1, 3, 7, 2, 0, 4, 6, 5] = out564 :=
  of_decide_eq_true checkedBatch560.2.2.2.2

def out565 : List Schedule := []

def out566 : List Schedule := []

def out567 : List Schedule := []

def out568 : List Schedule := []

def out569 : List Schedule := []

private theorem checkedBatch565 :
    (decide (fastSearch 5 11 [3, 1, 0, 2, 7, 6, 4, 5] = out565) = true) ∧
    (decide (fastSearch 5 11 [1, 3, 2, 0, 7, 6, 4, 5] = out566) = true) ∧
    (decide (fastSearch 5 10 [3, 1, 7, 0, 2, 6, 4, 5] = out567) = true) ∧
    (decide (fastSearch 5 10 [3, 1, 0, 7, 6, 2, 4, 5] = out568) = true) ∧
    (decide (fastSearch 5 10 [1, 3, 7, 0, 6, 2, 4, 5] = out569) = true) := by decide +kernel

theorem checked565 : fastSearch 5 11 [3, 1, 0, 2, 7, 6, 4, 5] = out565 :=
  of_decide_eq_true checkedBatch565.1

theorem checked566 : fastSearch 5 11 [1, 3, 2, 0, 7, 6, 4, 5] = out566 :=
  of_decide_eq_true checkedBatch565.2.1

theorem checked567 : fastSearch 5 10 [3, 1, 7, 0, 2, 6, 4, 5] = out567 :=
  of_decide_eq_true checkedBatch565.2.2.1

theorem checked568 : fastSearch 5 10 [3, 1, 0, 7, 6, 2, 4, 5] = out568 :=
  of_decide_eq_true checkedBatch565.2.2.2.1

theorem checked569 : fastSearch 5 10 [1, 3, 7, 0, 6, 2, 4, 5] = out569 :=
  of_decide_eq_true checkedBatch565.2.2.2.2

def out570 : List Schedule := []

def out572 : List Schedule := []

def out574 : List Schedule := []

private theorem checkedBatch570 :
    (decide (fastSearch 5 10 [3, 1, 7, 0, 6, 2, 5, 4] = out570) = true) ∧
    (decide (fastNext 5 [1, 3, 0, 7, 2, 6, 4, 5] = [[[1, 3], [0, 7], [2], [6], [4], [5]],
      [[1, 3], [0], [7], [2, 6], [4], [5]],
      [[1], [3], [0, 7], [2, 6], [4], [5]],
      [[1, 3], [0, 7], [2, 6], [4, 5]]]) = true) ∧
    (decide (fastSearch 5 11 [3, 1, 7, 2, 0, 6, 4, 5] = out572) = true) ∧
    (decide (fastNext 5 [1, 3, 0, 2, 7, 4, 6, 5] = [[[1, 3], [0, 2], [7], [4], [6], [5]],
      [[1, 3], [0], [2, 7], [4], [6], [5]],
      [[1], [3], [0, 2, 7], [4], [6], [5]],
      [[1, 3], [0], [2], [7], [4, 6], [5]],
      [[1], [3], [0, 2], [7], [4, 6], [5]],
      [[1], [3], [0], [2, 7], [4, 6], [5]],
      [[1, 3], [0, 2, 7], [4, 6], [5]]]) = true) ∧
    (decide (fastSearch 5 11 [1, 7, 3, 0, 4, 2, 6, 5] = out574) = true) := by decide +kernel

theorem checked570 : fastSearch 5 10 [3, 1, 7, 0, 6, 2, 5, 4] = out570 :=
  of_decide_eq_true checkedBatch570.1

theorem next571 : fastNext 5 [1, 3, 0, 7, 2, 6, 4, 5] = [[[1, 3], [0, 7], [2], [6], [4], [5]], [[1, 3], [0], [7], [2, 6], [4], [5]], [[1], [3], [0, 7], [2, 6], [4], [5]], [[1, 3], [0, 7], [2, 6], [4, 5]]] :=
  of_decide_eq_true checkedBatch570.2.1

theorem checked572 : fastSearch 5 11 [3, 1, 7, 2, 0, 6, 4, 5] = out572 :=
  of_decide_eq_true checkedBatch570.2.2.1

theorem next573 : fastNext 5 [1, 3, 0, 2, 7, 4, 6, 5] = [[[1, 3], [0, 2], [7], [4], [6], [5]], [[1, 3], [0], [2, 7], [4], [6], [5]], [[1], [3], [0, 2, 7], [4], [6], [5]], [[1, 3], [0], [2], [7], [4, 6], [5]], [[1], [3], [0, 2], [7], [4, 6], [5]], [[1], [3], [0], [2, 7], [4, 6], [5]], [[1, 3], [0, 2, 7], [4, 6], [5]]] :=
  of_decide_eq_true checkedBatch570.2.2.2.1

theorem checked574 : fastSearch 5 11 [1, 7, 3, 0, 4, 2, 6, 5] = out574 :=
  of_decide_eq_true checkedBatch570.2.2.2.2

def out575 : List Schedule := []

def out576 : List Schedule := []

def out579 : List Schedule := []

private theorem checkedBatch575 :
    (decide (fastSearch 5 11 [1, 3, 0, 7, 4, 6, 2, 5] = out575) = true) ∧
    (decide (fastSearch 5 11 [1, 0, 7, 3, 4, 6, 2, 5] = out576) = true) ∧
    (decide (fastNext 5 [1, 0, 3, 7, 4, 2, 6, 5] = [[[1], [0, 3, 7], [4], [2], [6], [5]],
      [[1], [0, 3], [7], [4], [2, 6], [5]],
      [[1], [0], [3, 7], [4], [2, 6], [5]]]) = true) ∧
    (decide (fastNext 5 [1, 0, 3, 2, 4, 7, 6, 5] = [[[1], [0, 3], [2, 4], [7], [6], [5]],
      [[1], [0, 3], [2], [4, 7], [6], [5]],
      [[1], [0], [3], [2, 4, 7], [6], [5]]]) = true) ∧
    (decide (fastSearch 5 12 [3, 0, 2, 1, 7, 4, 6, 5] = out579) = true) := by decide +kernel

theorem checked575 : fastSearch 5 11 [1, 3, 0, 7, 4, 6, 2, 5] = out575 :=
  of_decide_eq_true checkedBatch575.1

theorem checked576 : fastSearch 5 11 [1, 0, 7, 3, 4, 6, 2, 5] = out576 :=
  of_decide_eq_true checkedBatch575.2.1

theorem next577 : fastNext 5 [1, 0, 3, 7, 4, 2, 6, 5] = [[[1], [0, 3, 7], [4], [2], [6], [5]], [[1], [0, 3], [7], [4], [2, 6], [5]], [[1], [0], [3, 7], [4], [2, 6], [5]]] :=
  of_decide_eq_true checkedBatch575.2.2.1

theorem next578 : fastNext 5 [1, 0, 3, 2, 4, 7, 6, 5] = [[[1], [0, 3], [2, 4], [7], [6], [5]], [[1], [0, 3], [2], [4, 7], [6], [5]], [[1], [0], [3], [2, 4, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch575.2.2.2.1

theorem checked579 : fastSearch 5 12 [3, 0, 2, 1, 7, 4, 6, 5] = out579 :=
  of_decide_eq_true checkedBatch575.2.2.2.2

end MarkedDeterminantCoverage5
