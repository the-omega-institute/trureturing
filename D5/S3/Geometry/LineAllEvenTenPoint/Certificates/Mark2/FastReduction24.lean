/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction24
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction24.checked480
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out480 : List Schedule := []

def out482 : List Schedule := []

def out483 : List Schedule := []

def out484 : List Schedule := []

private theorem checkedBatch480 :
    (decide (fastSearch 2 12 [4, 2, 1, 0, 7, 5, 3, 6] = out480) = true) ∧
    (decide (fastNext 2 [0, 1, 2, 4, 3, 5, 7, 6] = [[[0], [1, 2, 4], [3], [5], [7], [6]],
      [[0, 1], [2], [4], [3, 5], [7], [6]],
      [[0, 1, 2, 4], [3, 5], [7], [6]],
      [[0, 1], [2], [4], [3], [5, 7], [6]],
      [[0, 1, 2, 4], [3], [5, 7], [6]],
      [[0], [1], [2], [4], [3, 5, 7], [6]],
      [[0], [1, 2], [4], [3, 5, 7], [6]],
      [[0, 1, 2], [4], [3, 5, 7], [6]],
      [[0], [1], [2, 4], [3, 5, 7], [6]],
      [[0], [1, 2, 4], [3, 5, 7], [6]],
      [[0, 1, 2, 4], [3, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 2 11 [2, 4, 1, 5, 0, 3, 7, 6] = out482) = true) ∧
    (decide (fastSearch 2 11 [2, 4, 1, 0, 5, 7, 3, 6] = out483) = true) ∧
    (decide (fastSearch 2 10 [2, 5, 4, 1, 0, 7, 3, 6] = out484) = true) := by decide +kernel

theorem checked480 : fastSearch 2 12 [4, 2, 1, 0, 7, 5, 3, 6] = out480 :=
  of_decide_eq_true checkedBatch480.1

theorem next481 : fastNext 2 [0, 1, 2, 4, 3, 5, 7, 6] = [[[0], [1, 2, 4], [3], [5], [7], [6]], [[0, 1], [2], [4], [3, 5], [7], [6]], [[0, 1, 2, 4], [3, 5], [7], [6]], [[0, 1], [2], [4], [3], [5, 7], [6]], [[0, 1, 2, 4], [3], [5, 7], [6]], [[0], [1], [2], [4], [3, 5, 7], [6]], [[0], [1, 2], [4], [3, 5, 7], [6]], [[0, 1, 2], [4], [3, 5, 7], [6]], [[0], [1], [2, 4], [3, 5, 7], [6]], [[0], [1, 2, 4], [3, 5, 7], [6]], [[0, 1, 2, 4], [3, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch480.2.1

theorem checked482 : fastSearch 2 11 [2, 4, 1, 5, 0, 3, 7, 6] = out482 :=
  of_decide_eq_true checkedBatch480.2.2.1

theorem checked483 : fastSearch 2 11 [2, 4, 1, 0, 5, 7, 3, 6] = out483 :=
  of_decide_eq_true checkedBatch480.2.2.2.1

theorem checked484 : fastSearch 2 10 [2, 5, 4, 1, 0, 7, 3, 6] = out484 :=
  of_decide_eq_true checkedBatch480.2.2.2.2

def out485 : List Schedule := []

def out486 : List Schedule := []

def out487 : List Schedule := []

def out488 : List Schedule := []

def out489 : List Schedule := []

private theorem checkedBatch485 :
    (decide (fastSearch 2 10 [2, 4, 1, 5, 7, 0, 3, 6] = out485) = true) ∧
    (decide (fastSearch 2 10 [2, 1, 5, 4, 7, 0, 3, 6] = out486) = true) ∧
    (decide (fastSearch 2 10 [2, 4, 1, 5, 0, 7, 6, 3] = out487) = true) ∧
    (decide (fastSearch 2 10 [2, 1, 5, 4, 0, 7, 6, 3] = out488) = true) ∧
    (decide (fastSearch 2 10 [2, 1, 4, 5, 7, 0, 6, 3] = out489) = true) := by decide +kernel

theorem checked485 : fastSearch 2 10 [2, 4, 1, 5, 7, 0, 3, 6] = out485 :=
  of_decide_eq_true checkedBatch485.1

theorem checked486 : fastSearch 2 10 [2, 1, 5, 4, 7, 0, 3, 6] = out486 :=
  of_decide_eq_true checkedBatch485.2.1

theorem checked487 : fastSearch 2 10 [2, 4, 1, 5, 0, 7, 6, 3] = out487 :=
  of_decide_eq_true checkedBatch485.2.2.1

theorem checked488 : fastSearch 2 10 [2, 1, 5, 4, 0, 7, 6, 3] = out488 :=
  of_decide_eq_true checkedBatch485.2.2.2.1

theorem checked489 : fastSearch 2 10 [2, 1, 4, 5, 7, 0, 6, 3] = out489 :=
  of_decide_eq_true checkedBatch485.2.2.2.2

def out490 : List Schedule := []

def out493 : List Schedule := []

def out494 : List Schedule := []

private theorem checkedBatch490 :
    (decide (fastSearch 2 10 [2, 5, 4, 1, 7, 0, 6, 3] = out490) = true) ∧
    (decide (fastNext 2 [2, 1, 4, 5, 0, 7, 3, 6] = [[[2], [1, 4, 5], [0], [7], [3], [6]],
      [[2], [1, 4], [5], [0, 7], [3], [6]],
      [[2], [1], [4, 5], [0, 7], [3], [6]],
      [[2], [1, 4], [5], [0], [7], [3, 6]],
      [[2], [1], [4, 5], [0], [7], [3, 6]],
      [[2], [1], [4], [5], [0, 7], [3, 6]],
      [[2], [1, 4, 5], [0, 7], [3, 6]]]) = true) ∧
    (decide (fastNext 2 [2, 1, 4, 0, 5, 3, 7, 6] = [[[2], [1, 4], [0, 5], [3], [7], [6]],
      [[2], [1, 4], [0], [5], [3, 7], [6]],
      [[2], [1], [4], [0, 5], [3, 7], [6]]]) = true) ∧
    (decide (fastSearch 2 11 [2, 4, 1, 3, 0, 7, 5, 6] = out493) = true) ∧
    (decide (fastSearch 2 11 [2, 4, 1, 0, 7, 3, 5, 6] = out494) = true) := by decide +kernel

theorem checked490 : fastSearch 2 10 [2, 5, 4, 1, 7, 0, 6, 3] = out490 :=
  of_decide_eq_true checkedBatch490.1

theorem next491 : fastNext 2 [2, 1, 4, 5, 0, 7, 3, 6] = [[[2], [1, 4, 5], [0], [7], [3], [6]], [[2], [1, 4], [5], [0, 7], [3], [6]], [[2], [1], [4, 5], [0, 7], [3], [6]], [[2], [1, 4], [5], [0], [7], [3, 6]], [[2], [1], [4, 5], [0], [7], [3, 6]], [[2], [1], [4], [5], [0, 7], [3, 6]], [[2], [1, 4, 5], [0, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch490.2.1

theorem next492 : fastNext 2 [2, 1, 4, 0, 5, 3, 7, 6] = [[[2], [1, 4], [0, 5], [3], [7], [6]], [[2], [1, 4], [0], [5], [3, 7], [6]], [[2], [1], [4], [0, 5], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch490.2.2.1

theorem checked493 : fastSearch 2 11 [2, 4, 1, 3, 0, 7, 5, 6] = out493 :=
  of_decide_eq_true checkedBatch490.2.2.2.1

theorem checked494 : fastSearch 2 11 [2, 4, 1, 0, 7, 3, 5, 6] = out494 :=
  of_decide_eq_true checkedBatch490.2.2.2.2

def out495 : List Schedule := []

def out496 : List Schedule := []

def out497 : List Schedule := []

def out499 : List Schedule := []

private theorem checkedBatch495 :
    (decide (fastSearch 2 11 [2, 1, 4, 7, 3, 0, 5, 6] = out495) = true) ∧
    (decide (fastSearch 2 10 [2, 4, 1, 7, 0, 3, 6, 5] = out496) = true) ∧
    (decide (fastSearch 2 10 [2, 1, 4, 7, 0, 6, 3, 5] = out497) = true) ∧
    (decide (fastNext 2 [2, 1, 4, 0, 7, 3, 6, 5] = [[[2], [1, 4], [0, 7], [3], [6], [5]],
      [[2], [1, 4], [0], [7], [3, 6], [5]],
      [[2], [1], [4], [0, 7], [3, 6], [5]]]) = true) ∧
    (decide (fastSearch 2 11 [2, 4, 1, 7, 3, 0, 6, 5] = out499) = true) := by decide +kernel

theorem checked495 : fastSearch 2 11 [2, 1, 4, 7, 3, 0, 5, 6] = out495 :=
  of_decide_eq_true checkedBatch495.1

theorem checked496 : fastSearch 2 10 [2, 4, 1, 7, 0, 3, 6, 5] = out496 :=
  of_decide_eq_true checkedBatch495.2.1

theorem checked497 : fastSearch 2 10 [2, 1, 4, 7, 0, 6, 3, 5] = out497 :=
  of_decide_eq_true checkedBatch495.2.2.1

theorem next498 : fastNext 2 [2, 1, 4, 0, 7, 3, 6, 5] = [[[2], [1, 4], [0, 7], [3], [6], [5]], [[2], [1, 4], [0], [7], [3, 6], [5]], [[2], [1], [4], [0, 7], [3, 6], [5]]] :=
  of_decide_eq_true checkedBatch495.2.2.2.1

theorem checked499 : fastSearch 2 11 [2, 4, 1, 7, 3, 0, 6, 5] = out499 :=
  of_decide_eq_true checkedBatch495.2.2.2.2

end MarkedDeterminantCoverage2
