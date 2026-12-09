/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction24
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction24.checked480
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out480 : List Schedule := []

def out481 : List Schedule := []

def out482 : List Schedule := []

def out483 : List Schedule := []

private theorem checkedBatch480 :
    (decide (fastSearch 5 10 [3, 0, 1, 4, 7, 5, 6, 2] = out480) = true) ∧
    (decide (fastSearch 5 10 [0, 3, 4, 1, 7, 5, 6, 2] = out481) = true) ∧
    (decide (fastSearch 5 10 [0, 3, 1, 7, 4, 5, 6, 2] = out482) = true) ∧
    (decide (fastSearch 5 10 [3, 0, 7, 4, 1, 5, 6, 2] = out483) = true) ∧
    (decide (fastNext 5 [0, 3, 1, 4, 7, 5, 2, 6] = [[[0, 3], [1, 4], [7], [5], [2], [6]],
      [[0, 3], [1], [4, 7], [5], [2], [6]],
      [[0], [3], [1, 4, 7], [5], [2], [6]],
      [[0, 3], [1], [4], [7], [5], [2, 6]],
      [[0], [3], [1, 4], [7], [5], [2, 6]],
      [[0], [3], [1], [4, 7], [5], [2, 6]],
      [[0, 3], [1, 4, 7], [5], [2, 6]]]) = true) := by decide +kernel

theorem checked480 : fastSearch 5 10 [3, 0, 1, 4, 7, 5, 6, 2] = out480 :=
  of_decide_eq_true checkedBatch480.1

theorem checked481 : fastSearch 5 10 [0, 3, 4, 1, 7, 5, 6, 2] = out481 :=
  of_decide_eq_true checkedBatch480.2.1

theorem checked482 : fastSearch 5 10 [0, 3, 1, 7, 4, 5, 6, 2] = out482 :=
  of_decide_eq_true checkedBatch480.2.2.1

theorem checked483 : fastSearch 5 10 [3, 0, 7, 4, 1, 5, 6, 2] = out483 :=
  of_decide_eq_true checkedBatch480.2.2.2.1

theorem next484 : fastNext 5 [0, 3, 1, 4, 7, 5, 2, 6] = [[[0, 3], [1, 4], [7], [5], [2], [6]], [[0, 3], [1], [4, 7], [5], [2], [6]], [[0], [3], [1, 4, 7], [5], [2], [6]], [[0, 3], [1], [4], [7], [5], [2, 6]], [[0], [3], [1, 4], [7], [5], [2, 6]], [[0], [3], [1], [4, 7], [5], [2, 6]], [[0, 3], [1, 4, 7], [5], [2, 6]]] :=
  of_decide_eq_true checkedBatch480.2.2.2.2

def out485 : List Schedule := []

def out487 : List Schedule := []

def out488 : List Schedule := []

def out489 : List Schedule := []

private theorem checkedBatch485 :
    (decide (fastSearch 5 11 [3, 0, 4, 1, 7, 5, 2, 6] = out485) = true) ∧
    (decide (fastNext 5 [0, 3, 1, 4, 2, 5, 7, 6] = [[[0, 3], [1, 4], [2], [5], [7], [6]],
      [[0], [3], [1], [4], [2, 5, 7], [6]],
      [[0, 3], [1, 4], [2, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 5 12 [3, 1, 0, 2, 5, 4, 7, 6] = out487) = true) ∧
    (decide (fastSearch 5 12 [3, 1, 0, 5, 4, 2, 7, 6] = out488) = true) ∧
    (decide (fastSearch 5 12 [3, 1, 0, 2, 4, 7, 5, 6] = out489) = true) := by decide +kernel

theorem checked485 : fastSearch 5 11 [3, 0, 4, 1, 7, 5, 2, 6] = out485 :=
  of_decide_eq_true checkedBatch485.1

theorem next486 : fastNext 5 [0, 3, 1, 4, 2, 5, 7, 6] = [[[0, 3], [1, 4], [2], [5], [7], [6]], [[0], [3], [1], [4], [2, 5, 7], [6]], [[0, 3], [1, 4], [2, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch485.2.1

theorem checked487 : fastSearch 5 12 [3, 1, 0, 2, 5, 4, 7, 6] = out487 :=
  of_decide_eq_true checkedBatch485.2.2.1

theorem checked488 : fastSearch 5 12 [3, 1, 0, 5, 4, 2, 7, 6] = out488 :=
  of_decide_eq_true checkedBatch485.2.2.2.1

theorem checked489 : fastSearch 5 12 [3, 1, 0, 2, 4, 7, 5, 6] = out489 :=
  of_decide_eq_true checkedBatch485.2.2.2.2

def out490 : List Schedule := []

def out491 : List Schedule := [[[[1], [0, 3, 7], [2, 5], [4], [6]], [[1], [7], [3], [0, 5], [2, 4, 6]], [[1, 7], [3], [5], [0, 6], [4], [2]], [[7], [1, 3, 5, 6], [0, 4], [2]], [[7], [6], [5], [3], [1, 4], [0, 2]], [[7], [6], [5], [3, 4], [1, 2], [0]]]]

def out492 : List Schedule := []

def out493 : List Schedule := []

def out494 : List Schedule := []

private theorem checkedBatch490 :
    (decide (fastSearch 5 11 [3, 1, 0, 2, 7, 5, 4, 6] = out490) = true) ∧
    (decide (fastSearch 5 11 [1, 0, 3, 7, 2, 5, 4, 6] = out491) = true) ∧
    (decide (fastSearch 5 11 [0, 3, 1, 7, 2, 5, 4, 6] = out492) = true) ∧
    (decide (fastSearch 5 11 [0, 3, 1, 2, 7, 5, 6, 4] = out493) = true) ∧
    (decide (fastSearch 5 11 [0, 1, 3, 7, 2, 5, 6, 4] = out494) = true) := by decide +kernel

theorem checked490 : fastSearch 5 11 [3, 1, 0, 2, 7, 5, 4, 6] = out490 :=
  of_decide_eq_true checkedBatch490.1

theorem checked491 : fastSearch 5 11 [1, 0, 3, 7, 2, 5, 4, 6] = out491 :=
  of_decide_eq_true checkedBatch490.2.1

theorem checked492 : fastSearch 5 11 [0, 3, 1, 7, 2, 5, 4, 6] = out492 :=
  of_decide_eq_true checkedBatch490.2.2.1

theorem checked493 : fastSearch 5 11 [0, 3, 1, 2, 7, 5, 6, 4] = out493 :=
  of_decide_eq_true checkedBatch490.2.2.2.1

theorem checked494 : fastSearch 5 11 [0, 1, 3, 7, 2, 5, 6, 4] = out494 :=
  of_decide_eq_true checkedBatch490.2.2.2.2

def out495 : List Schedule := []

def out497 : List Schedule := []

def out498 : List Schedule := []

def out499 : List Schedule := []

private theorem checkedBatch495 :
    (decide (fastSearch 5 11 [3, 1, 0, 7, 2, 5, 6, 4] = out495) = true) ∧
    (decide (fastNext 5 [0, 1, 3, 2, 7, 5, 4, 6] = [[[0, 1, 3], [2], [7], [5], [4], [6]],
      [[0, 1], [3], [2, 7], [5], [4], [6]],
      [[0], [1, 3], [2, 7], [5], [4], [6]],
      [[0, 1], [3], [2], [7], [5], [4, 6]],
      [[0], [1, 3], [2], [7], [5], [4, 6]],
      [[0], [1], [3], [2, 7], [5], [4, 6]],
      [[0, 1, 3], [2, 7], [5], [4, 6]]]) = true) ∧
    (decide (fastSearch 5 12 [3, 1, 0, 2, 7, 5, 4, 6] = out497) = true) ∧
    (decide (fastSearch 5 12 [1, 0, 3, 7, 5, 4, 2, 6] = out498) = true) ∧
    (decide (fastSearch 5 12 [0, 3, 1, 7, 5, 4, 2, 6] = out499) = true) := by decide +kernel

theorem checked495 : fastSearch 5 11 [3, 1, 0, 7, 2, 5, 6, 4] = out495 :=
  of_decide_eq_true checkedBatch495.1

theorem next496 : fastNext 5 [0, 1, 3, 2, 7, 5, 4, 6] = [[[0, 1, 3], [2], [7], [5], [4], [6]], [[0, 1], [3], [2, 7], [5], [4], [6]], [[0], [1, 3], [2, 7], [5], [4], [6]], [[0, 1], [3], [2], [7], [5], [4, 6]], [[0], [1, 3], [2], [7], [5], [4, 6]], [[0], [1], [3], [2, 7], [5], [4, 6]], [[0, 1, 3], [2, 7], [5], [4, 6]]] :=
  of_decide_eq_true checkedBatch495.2.1

theorem checked497 : fastSearch 5 12 [3, 1, 0, 2, 7, 5, 4, 6] = out497 :=
  of_decide_eq_true checkedBatch495.2.2.1

theorem checked498 : fastSearch 5 12 [1, 0, 3, 7, 5, 4, 2, 6] = out498 :=
  of_decide_eq_true checkedBatch495.2.2.2.1

theorem checked499 : fastSearch 5 12 [0, 3, 1, 7, 5, 4, 2, 6] = out499 :=
  of_decide_eq_true checkedBatch495.2.2.2.2

end MarkedDeterminantCoverage5
