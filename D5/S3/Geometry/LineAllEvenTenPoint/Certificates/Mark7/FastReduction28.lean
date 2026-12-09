/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction28
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction28.checked560
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out560 : List Schedule := []

def out561 : List Schedule := []

def out562 : List Schedule := []

def out563 : List Schedule := []

def out564 : List Schedule := []

private theorem checkedBatch560 :
    (decide (fastSearch 7 10 [2, 4, 0, 5, 3, 1, 6, 7] = out560) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 5, 4, 3, 1, 6, 7] = out561) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 5, 4, 1, 6, 3, 7] = out562) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 4, 5, 6, 3, 1, 7] = out563) = true) ∧
    (decide (fastSearch 7 10 [2, 5, 4, 0, 6, 3, 1, 7] = out564) = true) := by decide +kernel

theorem checked560 : fastSearch 7 10 [2, 4, 0, 5, 3, 1, 6, 7] = out560 :=
  of_decide_eq_true checkedBatch560.1

theorem checked561 : fastSearch 7 10 [2, 0, 5, 4, 3, 1, 6, 7] = out561 :=
  of_decide_eq_true checkedBatch560.2.1

theorem checked562 : fastSearch 7 10 [2, 0, 5, 4, 1, 6, 3, 7] = out562 :=
  of_decide_eq_true checkedBatch560.2.2.1

theorem checked563 : fastSearch 7 10 [2, 0, 4, 5, 6, 3, 1, 7] = out563 :=
  of_decide_eq_true checkedBatch560.2.2.2.1

theorem checked564 : fastSearch 7 10 [2, 5, 4, 0, 6, 3, 1, 7] = out564 :=
  of_decide_eq_true checkedBatch560.2.2.2.2

def out565 : List Schedule := []

def out566 : List Schedule := []

def out567 : List Schedule := []

def out568 : List Schedule := []

def out569 : List Schedule := []

private theorem checkedBatch565 :
    (decide (fastSearch 7 10 [2, 5, 4, 0, 1, 3, 7, 6] = out565) = true) ∧
    (decide (fastSearch 7 10 [2, 5, 4, 0, 1, 7, 6, 3] = out566) = true) ∧
    (decide (fastSearch 7 10 [2, 4, 0, 5, 7, 6, 3, 1] = out567) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 5, 4, 7, 6, 3, 1] = out568) = true) ∧
    (decide (fastSearch 7 10 [2, 5, 4, 0, 7, 6, 3, 1] = out569) = true) := by decide +kernel

theorem checked565 : fastSearch 7 10 [2, 5, 4, 0, 1, 3, 7, 6] = out565 :=
  of_decide_eq_true checkedBatch565.1

theorem checked566 : fastSearch 7 10 [2, 5, 4, 0, 1, 7, 6, 3] = out566 :=
  of_decide_eq_true checkedBatch565.2.1

theorem checked567 : fastSearch 7 10 [2, 4, 0, 5, 7, 6, 3, 1] = out567 :=
  of_decide_eq_true checkedBatch565.2.2.1

theorem checked568 : fastSearch 7 10 [2, 0, 5, 4, 7, 6, 3, 1] = out568 :=
  of_decide_eq_true checkedBatch565.2.2.2.1

theorem checked569 : fastSearch 7 10 [2, 5, 4, 0, 7, 6, 3, 1] = out569 :=
  of_decide_eq_true checkedBatch565.2.2.2.2

def out571 : List Schedule := []

def out572 : List Schedule := []

def out573 : List Schedule := []

def out574 : List Schedule := []

private theorem checkedBatch570 :
    (decide (fastNext 7 [2, 0, 4, 5, 1, 3, 6, 7] = [[[2], [0, 4, 5], [1], [3], [6], [7]],
      [[2], [0, 4], [5], [1, 3], [6], [7]],
      [[2], [0], [4, 5], [1, 3], [6], [7]],
      [[2], [0, 4], [5], [1], [3, 6], [7]],
      [[2], [0], [4, 5], [1], [3, 6], [7]],
      [[2], [0], [4], [5], [1, 3, 6], [7]],
      [[2], [0, 4, 5], [1, 3, 6], [7]],
      [[2], [0, 4, 5], [1], [3], [6, 7]],
      [[2], [0, 4, 5], [1], [3, 6, 7]],
      [[2], [0, 4], [5], [1, 3, 6, 7]],
      [[2], [0], [4, 5], [1, 3, 6, 7]],
      [[2], [0, 4, 5], [1, 3, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 5, 2, 1, 3, 6, 7] = out571) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 2, 5, 3, 1, 6, 7] = out572) = true) ∧
    (decide (fastSearch 7 10 [0, 4, 5, 2, 3, 1, 6, 7] = out573) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 2, 5, 1, 6, 3, 7] = out574) = true) := by decide +kernel

theorem next570 : fastNext 7 [2, 0, 4, 5, 1, 3, 6, 7] = [[[2], [0, 4, 5], [1], [3], [6], [7]], [[2], [0, 4], [5], [1, 3], [6], [7]], [[2], [0], [4, 5], [1, 3], [6], [7]], [[2], [0, 4], [5], [1], [3, 6], [7]], [[2], [0], [4, 5], [1], [3, 6], [7]], [[2], [0], [4], [5], [1, 3, 6], [7]], [[2], [0, 4, 5], [1, 3, 6], [7]], [[2], [0, 4, 5], [1], [3], [6, 7]], [[2], [0, 4, 5], [1], [3, 6, 7]], [[2], [0, 4], [5], [1, 3, 6, 7]], [[2], [0], [4, 5], [1, 3, 6, 7]], [[2], [0, 4, 5], [1, 3, 6, 7]]] :=
  of_decide_eq_true checkedBatch570.1

theorem checked571 : fastSearch 7 10 [4, 0, 5, 2, 1, 3, 6, 7] = out571 :=
  of_decide_eq_true checkedBatch570.2.1

theorem checked572 : fastSearch 7 10 [4, 0, 2, 5, 3, 1, 6, 7] = out572 :=
  of_decide_eq_true checkedBatch570.2.2.1

theorem checked573 : fastSearch 7 10 [0, 4, 5, 2, 3, 1, 6, 7] = out573 :=
  of_decide_eq_true checkedBatch570.2.2.2.1

theorem checked574 : fastSearch 7 10 [4, 0, 2, 5, 1, 6, 3, 7] = out574 :=
  of_decide_eq_true checkedBatch570.2.2.2.2

def out575 : List Schedule := []

def out576 : List Schedule := []

def out577 : List Schedule := []

def out578 : List Schedule := []

def out579 : List Schedule := []

private theorem checkedBatch575 :
    (decide (fastSearch 7 10 [0, 4, 5, 2, 1, 6, 3, 7] = out575) = true) ∧
    (decide (fastSearch 7 10 [0, 4, 2, 5, 6, 3, 1, 7] = out576) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 5, 2, 6, 3, 1, 7] = out577) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 5, 2, 3, 1, 7, 6] = out578) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 5, 2, 1, 7, 6, 3] = out579) = true) := by decide +kernel

theorem checked575 : fastSearch 7 10 [0, 4, 5, 2, 1, 6, 3, 7] = out575 :=
  of_decide_eq_true checkedBatch575.1

theorem checked576 : fastSearch 7 10 [0, 4, 2, 5, 6, 3, 1, 7] = out576 :=
  of_decide_eq_true checkedBatch575.2.1

theorem checked577 : fastSearch 7 10 [4, 0, 5, 2, 6, 3, 1, 7] = out577 :=
  of_decide_eq_true checkedBatch575.2.2.1

theorem checked578 : fastSearch 7 10 [4, 0, 5, 2, 3, 1, 7, 6] = out578 :=
  of_decide_eq_true checkedBatch575.2.2.2.1

theorem checked579 : fastSearch 7 10 [4, 0, 5, 2, 1, 7, 6, 3] = out579 :=
  of_decide_eq_true checkedBatch575.2.2.2.2

end MarkedDeterminantCoverage7
