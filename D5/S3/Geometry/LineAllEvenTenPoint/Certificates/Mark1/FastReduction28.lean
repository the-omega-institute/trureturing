/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction28
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction28.checked560
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out560 : List Schedule := []

def out561 : List Schedule := []

def out562 : List Schedule := []

def out564 : List Schedule := []

private theorem checkedBatch560 :
    (decide (fastSearch 1 12 [2, 1, 0, 4, 7, 5, 3, 6] = out560) = true) ∧
    (decide (fastSearch 1 12 [0, 4, 2, 1, 7, 5, 3, 6] = out561) = true) ∧
    (decide (fastSearch 1 12 [4, 2, 1, 0, 7, 5, 3, 6] = out562) = true) ∧
    (decide (fastNext 1 [0, 1, 2, 4, 3, 5, 7, 6] = [[[0, 1, 2], [4], [3], [5], [7], [6]],
      [[0], [1], [2, 4], [3, 5], [7], [6]],
      [[0, 1, 2, 4], [3, 5], [7], [6]],
      [[0], [1], [2, 4], [3], [5, 7], [6]],
      [[0, 1, 2, 4], [3], [5, 7], [6]],
      [[0], [1], [2], [4], [3, 5, 7], [6]],
      [[0, 1], [2], [4], [3, 5, 7], [6]],
      [[0], [1, 2], [4], [3, 5, 7], [6]],
      [[0, 1, 2], [4], [3, 5, 7], [6]],
      [[0], [1, 2, 4], [3, 5, 7], [6]],
      [[0, 1, 2, 4], [3, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 1 13 [2, 1, 0, 4, 3, 5, 7, 6] = out564) = true) := by decide +kernel

theorem checked560 : fastSearch 1 12 [2, 1, 0, 4, 7, 5, 3, 6] = out560 :=
  of_decide_eq_true checkedBatch560.1

theorem checked561 : fastSearch 1 12 [0, 4, 2, 1, 7, 5, 3, 6] = out561 :=
  of_decide_eq_true checkedBatch560.2.1

theorem checked562 : fastSearch 1 12 [4, 2, 1, 0, 7, 5, 3, 6] = out562 :=
  of_decide_eq_true checkedBatch560.2.2.1

theorem next563 : fastNext 1 [0, 1, 2, 4, 3, 5, 7, 6] = [[[0, 1, 2], [4], [3], [5], [7], [6]], [[0], [1], [2, 4], [3, 5], [7], [6]], [[0, 1, 2, 4], [3, 5], [7], [6]], [[0], [1], [2, 4], [3], [5, 7], [6]], [[0, 1, 2, 4], [3], [5, 7], [6]], [[0], [1], [2], [4], [3, 5, 7], [6]], [[0, 1], [2], [4], [3, 5, 7], [6]], [[0], [1, 2], [4], [3, 5, 7], [6]], [[0, 1, 2], [4], [3, 5, 7], [6]], [[0], [1, 2, 4], [3, 5, 7], [6]], [[0, 1, 2, 4], [3, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch560.2.2.2.1

theorem checked564 : fastSearch 1 13 [2, 1, 0, 4, 3, 5, 7, 6] = out564 :=
  of_decide_eq_true checkedBatch560.2.2.2.2

def out565 : List Schedule := []

def out566 : List Schedule := []

def out567 : List Schedule := []

def out568 : List Schedule := []

def out569 : List Schedule := []

private theorem checkedBatch565 :
    (decide (fastSearch 1 13 [0, 4, 3, 2, 1, 5, 7, 6] = out565) = true) ∧
    (decide (fastSearch 1 13 [4, 3, 2, 1, 0, 5, 7, 6] = out566) = true) ∧
    (decide (fastSearch 1 11 [5, 1, 0, 3, 2, 4, 7, 6] = out567) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 5, 3, 7, 4, 2, 6] = out568) = true) ∧
    (decide (fastSearch 1 11 [1, 0, 5, 3, 7, 4, 2, 6] = out569) = true) := by decide +kernel

theorem checked565 : fastSearch 1 13 [0, 4, 3, 2, 1, 5, 7, 6] = out565 :=
  of_decide_eq_true checkedBatch565.1

theorem checked566 : fastSearch 1 13 [4, 3, 2, 1, 0, 5, 7, 6] = out566 :=
  of_decide_eq_true checkedBatch565.2.1

theorem checked567 : fastSearch 1 11 [5, 1, 0, 3, 2, 4, 7, 6] = out567 :=
  of_decide_eq_true checkedBatch565.2.2.1

theorem checked568 : fastSearch 1 11 [0, 1, 5, 3, 7, 4, 2, 6] = out568 :=
  of_decide_eq_true checkedBatch565.2.2.2.1

theorem checked569 : fastSearch 1 11 [1, 0, 5, 3, 7, 4, 2, 6] = out569 :=
  of_decide_eq_true checkedBatch565.2.2.2.2

def out570 : List Schedule := []

def out571 : List Schedule := []

def out573 : List Schedule := []

def out574 : List Schedule := []

private theorem checkedBatch570 :
    (decide (fastSearch 1 11 [0, 5, 1, 3, 7, 4, 2, 6] = out570) = true) ∧
    (decide (fastSearch 1 11 [5, 1, 0, 3, 7, 4, 2, 6] = out571) = true) ∧
    (decide (fastNext 1 [0, 1, 5, 3, 2, 4, 7, 6] = [[[0, 1, 5], [3], [2], [4], [7], [6]],
      [[0], [1], [5], [3], [2, 4, 7], [6]],
      [[0, 1], [5], [3], [2, 4, 7], [6]],
      [[0], [1, 5], [3], [2, 4, 7], [6]],
      [[0, 1, 5], [3], [2, 4, 7], [6]]]) = true) ∧
    (decide (fastSearch 1 11 [1, 5, 0, 3, 4, 2, 7, 6] = out573) = true) ∧
    (decide (fastSearch 1 11 [1, 5, 0, 3, 2, 7, 4, 6] = out574) = true) := by decide +kernel

theorem checked570 : fastSearch 1 11 [0, 5, 1, 3, 7, 4, 2, 6] = out570 :=
  of_decide_eq_true checkedBatch570.1

theorem checked571 : fastSearch 1 11 [5, 1, 0, 3, 7, 4, 2, 6] = out571 :=
  of_decide_eq_true checkedBatch570.2.1

theorem next572 : fastNext 1 [0, 1, 5, 3, 2, 4, 7, 6] = [[[0, 1, 5], [3], [2], [4], [7], [6]], [[0], [1], [5], [3], [2, 4, 7], [6]], [[0, 1], [5], [3], [2, 4, 7], [6]], [[0], [1, 5], [3], [2, 4, 7], [6]], [[0, 1, 5], [3], [2, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch570.2.2.1

theorem checked573 : fastSearch 1 11 [1, 5, 0, 3, 4, 2, 7, 6] = out573 :=
  of_decide_eq_true checkedBatch570.2.2.2.1

theorem checked574 : fastSearch 1 11 [1, 5, 0, 3, 2, 7, 4, 6] = out574 :=
  of_decide_eq_true checkedBatch570.2.2.2.2

def out576 : List Schedule := []

def out577 : List Schedule := []

def out578 : List Schedule := []

def out579 : List Schedule := []

private theorem checkedBatch575 :
    (decide (fastNext 1 [1, 0, 5, 3, 2, 4, 7, 6] = [[[1], [0, 5], [3], [2, 4], [7], [6]],
      [[1], [0, 5], [3], [2], [4, 7], [6]],
      [[1], [0], [5], [3], [2, 4, 7], [6]]]) = true) ∧
    (decide (fastSearch 1 12 [5, 3, 2, 1, 0, 4, 7, 6] = out576) = true) ∧
    (decide (fastSearch 1 11 [3, 1, 0, 2, 5, 7, 4, 6] = out577) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 3, 7, 5, 2, 4, 6] = out578) = true) ∧
    (decide (fastSearch 1 10 [1, 7, 3, 0, 5, 2, 4, 6] = out579) = true) := by decide +kernel

theorem next575 : fastNext 1 [1, 0, 5, 3, 2, 4, 7, 6] = [[[1], [0, 5], [3], [2, 4], [7], [6]], [[1], [0, 5], [3], [2], [4, 7], [6]], [[1], [0], [5], [3], [2, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch575.1

theorem checked576 : fastSearch 1 12 [5, 3, 2, 1, 0, 4, 7, 6] = out576 :=
  of_decide_eq_true checkedBatch575.2.1

theorem checked577 : fastSearch 1 11 [3, 1, 0, 2, 5, 7, 4, 6] = out577 :=
  of_decide_eq_true checkedBatch575.2.2.1

theorem checked578 : fastSearch 1 11 [0, 1, 3, 7, 5, 2, 4, 6] = out578 :=
  of_decide_eq_true checkedBatch575.2.2.2.1

theorem checked579 : fastSearch 1 10 [1, 7, 3, 0, 5, 2, 4, 6] = out579 :=
  of_decide_eq_true checkedBatch575.2.2.2.2

end MarkedDeterminantCoverage1
