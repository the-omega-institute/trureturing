/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction24
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction24.checked480
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out480 : List Schedule := []

def out481 : List Schedule := []

def out482 : List Schedule := []

def out483 : List Schedule := []

def out484 : List Schedule := []

private theorem checkedBatch480 :
    (decide (fastSearch 1 10 [0, 1, 4, 7, 3, 2, 6, 5] = out480) = true) ∧
    (decide (fastSearch 1 10 [4, 1, 0, 7, 3, 2, 6, 5] = out481) = true) ∧
    (decide (fastSearch 1 10 [0, 1, 4, 3, 7, 6, 5, 2] = out482) = true) ∧
    (decide (fastSearch 1 10 [1, 0, 4, 3, 7, 6, 5, 2] = out483) = true) ∧
    (decide (fastSearch 1 10 [0, 4, 1, 3, 7, 6, 5, 2] = out484) = true) := by decide +kernel

theorem checked480 : fastSearch 1 10 [0, 1, 4, 7, 3, 2, 6, 5] = out480 :=
  of_decide_eq_true checkedBatch480.1

theorem checked481 : fastSearch 1 10 [4, 1, 0, 7, 3, 2, 6, 5] = out481 :=
  of_decide_eq_true checkedBatch480.2.1

theorem checked482 : fastSearch 1 10 [0, 1, 4, 3, 7, 6, 5, 2] = out482 :=
  of_decide_eq_true checkedBatch480.2.2.1

theorem checked483 : fastSearch 1 10 [1, 0, 4, 3, 7, 6, 5, 2] = out483 :=
  of_decide_eq_true checkedBatch480.2.2.2.1

theorem checked484 : fastSearch 1 10 [0, 4, 1, 3, 7, 6, 5, 2] = out484 :=
  of_decide_eq_true checkedBatch480.2.2.2.2

def out485 : List Schedule := []

def out486 : List Schedule := []

def out488 : List Schedule := []

def out489 : List Schedule := []

private theorem checkedBatch485 :
    (decide (fastSearch 1 10 [4, 1, 0, 3, 7, 6, 5, 2] = out485) = true) ∧
    (decide (fastSearch 1 10 [4, 1, 0, 7, 3, 6, 5, 2] = out486) = true) ∧
    (decide (fastNext 1 [0, 1, 4, 3, 7, 2, 5, 6] = [[[0, 1, 4], [3], [7], [2], [5], [6]],
      [[0], [1], [4], [3, 7], [2, 5], [6]],
      [[0, 1, 4], [3, 7], [2, 5], [6]],
      [[0], [1], [4], [3, 7], [2], [5, 6]],
      [[0, 1, 4], [3, 7], [2], [5, 6]],
      [[0], [1], [4], [3], [7], [2, 5, 6]],
      [[0, 1], [4], [3], [7], [2, 5, 6]],
      [[0], [1, 4], [3], [7], [2, 5, 6]],
      [[0, 1, 4], [3], [7], [2, 5, 6]],
      [[0, 1, 4], [3, 7], [2, 5, 6]]]) = true) ∧
    (decide (fastSearch 1 11 [4, 3, 1, 0, 7, 2, 5, 6] = out488) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 3, 4, 7, 2, 6, 5] = out489) = true) := by decide +kernel

theorem checked485 : fastSearch 1 10 [4, 1, 0, 3, 7, 6, 5, 2] = out485 :=
  of_decide_eq_true checkedBatch485.1

theorem checked486 : fastSearch 1 10 [4, 1, 0, 7, 3, 6, 5, 2] = out486 :=
  of_decide_eq_true checkedBatch485.2.1

theorem next487 : fastNext 1 [0, 1, 4, 3, 7, 2, 5, 6] = [[[0, 1, 4], [3], [7], [2], [5], [6]], [[0], [1], [4], [3, 7], [2, 5], [6]], [[0, 1, 4], [3, 7], [2, 5], [6]], [[0], [1], [4], [3, 7], [2], [5, 6]], [[0, 1, 4], [3, 7], [2], [5, 6]], [[0], [1], [4], [3], [7], [2, 5, 6]], [[0, 1], [4], [3], [7], [2, 5, 6]], [[0], [1, 4], [3], [7], [2, 5, 6]], [[0, 1, 4], [3], [7], [2, 5, 6]], [[0, 1, 4], [3, 7], [2, 5, 6]]] :=
  of_decide_eq_true checkedBatch485.2.2.1

theorem checked488 : fastSearch 1 11 [4, 3, 1, 0, 7, 2, 5, 6] = out488 :=
  of_decide_eq_true checkedBatch485.2.2.2.1

theorem checked489 : fastSearch 1 11 [0, 1, 3, 4, 7, 2, 6, 5] = out489 :=
  of_decide_eq_true checkedBatch485.2.2.2.2

def out490 : List Schedule := []

def out491 : List Schedule := []

def out492 : List Schedule := []

def out493 : List Schedule := []

private theorem checkedBatch490 :
    (decide (fastSearch 1 11 [3, 1, 0, 4, 7, 2, 6, 5] = out490) = true) ∧
    (decide (fastSearch 1 11 [1, 0, 4, 3, 7, 2, 6, 5] = out491) = true) ∧
    (decide (fastSearch 1 11 [0, 4, 3, 1, 7, 2, 6, 5] = out492) = true) ∧
    (decide (fastSearch 1 11 [4, 3, 1, 0, 7, 2, 6, 5] = out493) = true) ∧
    (decide (fastNext 1 [0, 1, 3, 4, 2, 7, 5, 6] = [[[0, 1, 3], [4], [2], [7], [5], [6]],
      [[0], [1], [3, 4], [2, 7], [5], [6]],
      [[0, 1, 3, 4], [2, 7], [5], [6]],
      [[0], [1], [3, 4], [2], [7], [5, 6]],
      [[0, 1, 3, 4], [2], [7], [5, 6]],
      [[0], [1], [3], [4], [2, 7], [5, 6]],
      [[0, 1, 3], [4], [2, 7], [5, 6]],
      [[0, 1], [3, 4], [2, 7], [5, 6]],
      [[0], [1, 3, 4], [2, 7], [5, 6]],
      [[0, 1, 3, 4], [2, 7], [5, 6]]]) = true) := by decide +kernel

theorem checked490 : fastSearch 1 11 [3, 1, 0, 4, 7, 2, 6, 5] = out490 :=
  of_decide_eq_true checkedBatch490.1

theorem checked491 : fastSearch 1 11 [1, 0, 4, 3, 7, 2, 6, 5] = out491 :=
  of_decide_eq_true checkedBatch490.2.1

theorem checked492 : fastSearch 1 11 [0, 4, 3, 1, 7, 2, 6, 5] = out492 :=
  of_decide_eq_true checkedBatch490.2.2.1

theorem checked493 : fastSearch 1 11 [4, 3, 1, 0, 7, 2, 6, 5] = out493 :=
  of_decide_eq_true checkedBatch490.2.2.2.1

theorem next494 : fastNext 1 [0, 1, 3, 4, 2, 7, 5, 6] = [[[0, 1, 3], [4], [2], [7], [5], [6]], [[0], [1], [3, 4], [2, 7], [5], [6]], [[0, 1, 3, 4], [2, 7], [5], [6]], [[0], [1], [3, 4], [2], [7], [5, 6]], [[0, 1, 3, 4], [2], [7], [5, 6]], [[0], [1], [3], [4], [2, 7], [5, 6]], [[0, 1, 3], [4], [2, 7], [5, 6]], [[0, 1], [3, 4], [2, 7], [5, 6]], [[0], [1, 3, 4], [2, 7], [5, 6]], [[0, 1, 3, 4], [2, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch490.2.2.2.2

def out495 : List Schedule := []

def out496 : List Schedule := []

def out497 : List Schedule := []

def out498 : List Schedule := []

def out499 : List Schedule := []

private theorem checkedBatch495 :
    (decide (fastSearch 1 12 [3, 1, 0, 4, 2, 7, 5, 6] = out495) = true) ∧
    (decide (fastSearch 1 12 [0, 1, 3, 2, 7, 5, 4, 6] = out496) = true) ∧
    (decide (fastSearch 1 10 [1, 3, 7, 0, 5, 2, 4, 6] = out497) = true) ∧
    (decide (fastSearch 1 10 [1, 3, 7, 0, 2, 5, 6, 4] = out498) = true) ∧
    (decide (fastSearch 1 10 [1, 3, 0, 7, 5, 2, 6, 4] = out499) = true) := by decide +kernel

theorem checked495 : fastSearch 1 12 [3, 1, 0, 4, 2, 7, 5, 6] = out495 :=
  of_decide_eq_true checkedBatch495.1

theorem checked496 : fastSearch 1 12 [0, 1, 3, 2, 7, 5, 4, 6] = out496 :=
  of_decide_eq_true checkedBatch495.2.1

theorem checked497 : fastSearch 1 10 [1, 3, 7, 0, 5, 2, 4, 6] = out497 :=
  of_decide_eq_true checkedBatch495.2.2.1

theorem checked498 : fastSearch 1 10 [1, 3, 7, 0, 2, 5, 6, 4] = out498 :=
  of_decide_eq_true checkedBatch495.2.2.2.1

theorem checked499 : fastSearch 1 10 [1, 3, 0, 7, 5, 2, 6, 4] = out499 :=
  of_decide_eq_true checkedBatch495.2.2.2.2

end MarkedDeterminantCoverage1
