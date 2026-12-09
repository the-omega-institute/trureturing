/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction28
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction28.checked560
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out560 : List Schedule := []

def out561 : List Schedule := [[[[2], [3, 6, 7], [4], [0], [1], [5]], [[2, 7], [6], [3], [4], [0], [1, 5]], [[7], [2, 6], [3], [4], [0, 5], [1]], [[7], [6], [2, 3, 4, 5], [0, 1]]], [[[2], [3, 6], [7], [4], [0], [1, 5]], [[2, 6], [3, 7], [4], [0], [5], [1]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]], [[[2], [3, 6], [7], [4], [0], [1, 5]], [[2], [6], [3, 7], [4], [0, 5], [1]], [[2, 6, 7], [3], [4], [5], [0], [1]], [[7], [6], [2, 3, 4, 5], [0, 1]]]]

def out562 : List Schedule := []

def out563 : List Schedule := []

def out564 : List Schedule := [[[[2], [6], [3], [0, 4, 7], [5], [1]], [[2, 6], [3, 7], [4], [0], [5], [1]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]], [[[2], [6], [3], [0, 4, 7], [5], [1]], [[2], [6], [3, 7], [4], [0, 5], [1]], [[2, 6, 7], [3], [4], [5], [0], [1]], [[7], [6], [2, 3, 4, 5], [0, 1]]]]

private theorem checkedBatch560 :
    (decide (fastSearch 4 8 [6, 3, 2, 0, 7, 4, 1, 5] = out560) = true) ∧
    (decide (fastSearch 4 8 [2, 3, 6, 7, 4, 0, 1, 5] = out561) = true) ∧
    (decide (fastSearch 4 8 [6, 3, 2, 7, 4, 0, 1, 5] = out562) = true) ∧
    (decide (fastSearch 4 8 [3, 2, 6, 0, 4, 7, 5, 1] = out563) = true) ∧
    (decide (fastSearch 4 8 [2, 6, 3, 0, 4, 7, 5, 1] = out564) = true) := by decide +kernel

theorem checked560 : fastSearch 4 8 [6, 3, 2, 0, 7, 4, 1, 5] = out560 :=
  of_decide_eq_true checkedBatch560.1

theorem checked561 : fastSearch 4 8 [2, 3, 6, 7, 4, 0, 1, 5] = out561 :=
  of_decide_eq_true checkedBatch560.2.1

theorem checked562 : fastSearch 4 8 [6, 3, 2, 7, 4, 0, 1, 5] = out562 :=
  of_decide_eq_true checkedBatch560.2.2.1

theorem checked563 : fastSearch 4 8 [3, 2, 6, 0, 4, 7, 5, 1] = out563 :=
  of_decide_eq_true checkedBatch560.2.2.2.1

theorem checked564 : fastSearch 4 8 [2, 6, 3, 0, 4, 7, 5, 1] = out564 :=
  of_decide_eq_true checkedBatch560.2.2.2.2

def out565 : List Schedule := []

def out566 : List Schedule := [[[[2, 6], [3, 7], [4], [0], [5], [1]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]], [[[2], [6], [3, 7], [4], [0, 5], [1]], [[2, 6, 7], [3], [4], [5], [0], [1]], [[7], [6], [2, 3, 4, 5], [0, 1]]]]

def out567 : List Schedule := []

private theorem checkedBatch565 :
    (decide (fastSearch 4 8 [3, 2, 6, 7, 4, 0, 5, 1] = out565) = true) ∧
    (decide (fastSearch 4 8 [2, 6, 3, 7, 4, 0, 5, 1] = out566) = true) ∧
    (decide (fastSearch 4 8 [6, 3, 2, 7, 4, 0, 5, 1] = out567) = true) ∧
    (decide (fastNext 4 [2, 3, 6, 0, 4, 7, 1, 5] = [[[2, 3, 6], [0], [4], [7], [1], [5]],
      [[2, 3, 6], [0, 4], [7], [1], [5]],
      [[2, 3, 6], [0], [4, 7], [1], [5]],
      [[2], [3], [6], [0, 4, 7], [1], [5]],
      [[2, 3, 6], [0, 4, 7], [1], [5]],
      [[2, 3], [6], [0], [4], [7], [1, 5]],
      [[2], [3, 6], [0], [4], [7], [1, 5]],
      [[2, 3], [6], [0, 4, 7], [1, 5]],
      [[2], [3, 6], [0, 4, 7], [1, 5]],
      [[2, 3, 6], [0, 4, 7], [1, 5]]]) = true) ∧
    (decide (fastNext 4 [2, 3, 0, 6, 4, 1, 7, 5] = [[[2, 3], [0, 6], [4], [1], [7], [5]],
      [[2, 3], [0], [6], [4], [1, 7], [5]],
      [[2], [3], [0, 6], [4], [1, 7], [5]]]) = true) := by decide +kernel

theorem checked565 : fastSearch 4 8 [3, 2, 6, 7, 4, 0, 5, 1] = out565 :=
  of_decide_eq_true checkedBatch565.1

theorem checked566 : fastSearch 4 8 [2, 6, 3, 7, 4, 0, 5, 1] = out566 :=
  of_decide_eq_true checkedBatch565.2.1

theorem checked567 : fastSearch 4 8 [6, 3, 2, 7, 4, 0, 5, 1] = out567 :=
  of_decide_eq_true checkedBatch565.2.2.1

theorem next568 : fastNext 4 [2, 3, 6, 0, 4, 7, 1, 5] = [[[2, 3, 6], [0], [4], [7], [1], [5]], [[2, 3, 6], [0, 4], [7], [1], [5]], [[2, 3, 6], [0], [4, 7], [1], [5]], [[2], [3], [6], [0, 4, 7], [1], [5]], [[2, 3, 6], [0, 4, 7], [1], [5]], [[2, 3], [6], [0], [4], [7], [1, 5]], [[2], [3, 6], [0], [4], [7], [1, 5]], [[2, 3], [6], [0, 4, 7], [1, 5]], [[2], [3, 6], [0, 4, 7], [1, 5]], [[2, 3, 6], [0, 4, 7], [1, 5]]] :=
  of_decide_eq_true checkedBatch565.2.2.2.1

theorem next569 : fastNext 4 [2, 3, 0, 6, 4, 1, 7, 5] = [[[2, 3], [0, 6], [4], [1], [7], [5]], [[2, 3], [0], [6], [4], [1, 7], [5]], [[2], [3], [0, 6], [4], [1, 7], [5]]] :=
  of_decide_eq_true checkedBatch565.2.2.2.2

def out570 : List Schedule := [[[[2], [0, 6], [3], [4], [1, 7], [5]], [[2, 6], [0, 3], [4], [7], [1], [5]], [[6], [2], [3], [0, 4, 7], [1], [5]], [[6], [2, 3, 7], [4], [0], [1], [5]], [[6], [7], [3], [2, 4], [0, 1, 5]], [[6, 7], [3], [4], [2, 5], [1], [0]], [[7], [6], [3, 4, 5], [2], [1], [0]]], [[[2], [0, 6], [3], [4], [1, 7], [5]], [[2, 6], [0, 3], [4], [7], [1], [5]], [[6], [2], [3], [0, 4, 7], [1], [5]], [[6], [2], [3, 7], [4], [0], [1, 5]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]], [[[2], [0, 6], [3], [4], [1, 7], [5]], [[2], [6], [0], [3, 4, 7], [1], [5]], [[2], [6], [0, 7], [4], [3], [1, 5]], [[2, 6, 7], [0, 4], [3], [5], [1]], [[7], [6], [2], [4], [0, 3, 5], [1]], [[7], [6], [2, 4, 5], [3], [0], [1]], [[7], [6], [5], [4], [2, 3], [0, 1]]], [[[2], [0, 6], [3], [4], [1, 7], [5]], [[2, 6], [0, 3, 4, 7], [1], [5]], [[6], [2], [7], [4], [3], [0, 1, 5]], [[6], [2, 7], [4], [3, 5], [1], [0]], [[6], [7], [2, 4, 5], [3], [1], [0]], [[6, 7], [5], [4], [2, 3], [1], [0]]], [[[2], [0, 6], [3], [4], [1, 7], [5]], [[2], [6], [0, 3], [4], [7], [1, 5]], [[2], [6], [3], [0, 4, 7], [5], [1]], [[2, 6], [3, 7], [4], [0], [5], [1]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]], [[[2], [0, 6], [3], [4], [1, 7], [5]], [[2], [6], [0, 3], [4], [7], [1, 5]], [[2], [6], [3], [0, 4, 7], [5], [1]], [[2], [6], [3, 7], [4], [0, 5], [1]], [[2, 6, 7], [3], [4], [5], [0], [1]], [[7], [6], [2, 3, 4, 5], [0, 1]]], [[[2], [0, 6], [3], [4], [1, 7], [5]], [[2, 6], [0, 3, 4, 7], [1, 5]], [[6], [2, 7], [4], [3], [0, 5], [1]], [[6, 7], [2], [4], [3, 5], [0], [1]], [[7], [6], [2, 4, 5], [3], [0], [1]], [[7], [6], [5], [4], [2, 3], [0, 1]]], [[[2], [0, 6], [3], [4], [1, 7], [5]], [[2, 6], [0, 3, 4, 7], [1, 5]], [[6], [2, 7], [4], [3], [0, 5], [1]], [[6], [7], [2], [4], [3, 5], [0, 1]], [[6], [7], [2, 4, 5], [3], [1], [0]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

def out571 : List Schedule := [[[[2], [0, 3, 6], [4], [7], [5], [1]], [[2], [6], [3], [0, 4, 7], [5], [1]], [[2, 6], [3, 7], [4], [0], [5], [1]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]], [[[2], [0, 3, 6], [4], [7], [5], [1]], [[2], [6], [3], [0, 4, 7], [5], [1]], [[2], [6], [3, 7], [4], [0, 5], [1]], [[2, 6, 7], [3], [4], [5], [0], [1]], [[7], [6], [2, 3, 4, 5], [0, 1]]]]

def out572 : List Schedule := [[[[2], [6], [3], [0, 4, 7], [5], [1]], [[2, 6], [3, 7], [4], [0], [5], [1]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]], [[[2], [6], [3], [0, 4, 7], [5], [1]], [[2], [6], [3, 7], [4], [0, 5], [1]], [[2, 6, 7], [3], [4], [5], [0], [1]], [[7], [6], [2, 3, 4, 5], [0, 1]]]]

def out574 : List Schedule := []

private theorem checkedBatch570 :
    (decide (fastSearch 4 10 [2, 0, 6, 3, 4, 1, 7, 5] = out570) = true) ∧
    (decide (fastSearch 4 10 [2, 0, 3, 6, 4, 7, 5, 1] = out571) = true) ∧
    (decide (fastSearch 4 10 [2, 6, 3, 0, 4, 7, 5, 1] = out572) = true) ∧
    (decide (fastNext 4 [2, 0, 3, 6, 4, 1, 5, 7] = [[[2], [0, 3, 6], [4], [1], [5], [7]],
      [[2], [0, 3], [6], [4], [1, 5], [7]],
      [[2], [0], [3, 6], [4], [1, 5], [7]],
      [[2], [0, 3], [6], [4], [1], [5, 7]],
      [[2], [0], [3, 6], [4], [1], [5, 7]],
      [[2], [0], [3], [6], [4], [1, 5, 7]],
      [[2], [0, 3, 6], [4], [1, 5, 7]]]) = true) ∧
    (decide (fastSearch 4 10 [3, 2, 6, 4, 1, 0, 7, 5] = out574) = true) := by decide +kernel

theorem checked570 : fastSearch 4 10 [2, 0, 6, 3, 4, 1, 7, 5] = out570 :=
  of_decide_eq_true checkedBatch570.1

theorem checked571 : fastSearch 4 10 [2, 0, 3, 6, 4, 7, 5, 1] = out571 :=
  of_decide_eq_true checkedBatch570.2.1

theorem checked572 : fastSearch 4 10 [2, 6, 3, 0, 4, 7, 5, 1] = out572 :=
  of_decide_eq_true checkedBatch570.2.2.1

theorem next573 : fastNext 4 [2, 0, 3, 6, 4, 1, 5, 7] = [[[2], [0, 3, 6], [4], [1], [5], [7]], [[2], [0, 3], [6], [4], [1, 5], [7]], [[2], [0], [3, 6], [4], [1, 5], [7]], [[2], [0, 3], [6], [4], [1], [5, 7]], [[2], [0], [3, 6], [4], [1], [5, 7]], [[2], [0], [3], [6], [4], [1, 5, 7]], [[2], [0, 3, 6], [4], [1, 5, 7]]] :=
  of_decide_eq_true checkedBatch570.2.2.2.1

theorem checked574 : fastSearch 4 10 [3, 2, 6, 4, 1, 0, 7, 5] = out574 :=
  of_decide_eq_true checkedBatch570.2.2.2.2

def out575 : List Schedule := []

def out576 : List Schedule := []

def out577 : List Schedule := []

def out578 : List Schedule := []

def out579 : List Schedule := []

private theorem checkedBatch575 :
    (decide (fastSearch 4 10 [3, 2, 0, 1, 4, 7, 6, 5] = out575) = true) ∧
    (decide (fastSearch 4 10 [2, 3, 1, 0, 4, 7, 6, 5] = out576) = true) ∧
    (decide (fastSearch 4 10 [3, 2, 4, 1, 0, 7, 6, 5] = out577) = true) ∧
    (decide (fastSearch 4 10 [3, 2, 1, 0, 7, 6, 4, 5] = out578) = true) ∧
    (decide (fastSearch 4 10 [3, 2, 0, 7, 6, 4, 1, 5] = out579) = true) := by decide +kernel

theorem checked575 : fastSearch 4 10 [3, 2, 0, 1, 4, 7, 6, 5] = out575 :=
  of_decide_eq_true checkedBatch575.1

theorem checked576 : fastSearch 4 10 [2, 3, 1, 0, 4, 7, 6, 5] = out576 :=
  of_decide_eq_true checkedBatch575.2.1

theorem checked577 : fastSearch 4 10 [3, 2, 4, 1, 0, 7, 6, 5] = out577 :=
  of_decide_eq_true checkedBatch575.2.2.1

theorem checked578 : fastSearch 4 10 [3, 2, 1, 0, 7, 6, 4, 5] = out578 :=
  of_decide_eq_true checkedBatch575.2.2.2.1

theorem checked579 : fastSearch 4 10 [3, 2, 0, 7, 6, 4, 1, 5] = out579 :=
  of_decide_eq_true checkedBatch575.2.2.2.2

end MarkedDeterminantCoverage4
