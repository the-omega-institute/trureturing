/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction24
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction24.checked480
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out480 : List Schedule := []

def out481 : List Schedule := []

def out482 : List Schedule := []

def out483 : List Schedule := []

def out484 : List Schedule := []

private theorem checkedBatch480 :
    (decide (fastSearch 6 12 [0, 5, 2, 1, 4, 3, 6, 7] = out480) = true) ∧
    (decide (fastSearch 6 12 [2, 1, 0, 5, 4, 6, 3, 7] = out481) = true) ∧
    (decide (fastSearch 6 12 [0, 5, 2, 1, 4, 6, 3, 7] = out482) = true) ∧
    (decide (fastSearch 6 12 [5, 2, 1, 0, 4, 6, 3, 7] = out483) = true) ∧
    (decide (fastSearch 6 11 [5, 0, 2, 4, 1, 3, 7, 6] = out484) = true) := by decide +kernel

theorem checked480 : fastSearch 6 12 [0, 5, 2, 1, 4, 3, 6, 7] = out480 :=
  of_decide_eq_true checkedBatch480.1

theorem checked481 : fastSearch 6 12 [2, 1, 0, 5, 4, 6, 3, 7] = out481 :=
  of_decide_eq_true checkedBatch480.2.1

theorem checked482 : fastSearch 6 12 [0, 5, 2, 1, 4, 6, 3, 7] = out482 :=
  of_decide_eq_true checkedBatch480.2.2.1

theorem checked483 : fastSearch 6 12 [5, 2, 1, 0, 4, 6, 3, 7] = out483 :=
  of_decide_eq_true checkedBatch480.2.2.2.1

theorem checked484 : fastSearch 6 11 [5, 0, 2, 4, 1, 3, 7, 6] = out484 :=
  of_decide_eq_true checkedBatch480.2.2.2.2

def out485 : List Schedule := []

def out486 : List Schedule := []

def out488 : List Schedule := []

def out489 : List Schedule := []

private theorem checkedBatch485 :
    (decide (fastSearch 6 11 [5, 0, 2, 1, 4, 7, 3, 6] = out485) = true) ∧
    (decide (fastSearch 6 11 [0, 5, 2, 4, 1, 7, 3, 6] = out486) = true) ∧
    (decide (fastNext 6 [0, 5, 2, 1, 4, 3, 7, 6] = [[[0, 5], [2], [1, 4], [3], [7], [6]],
      [[0, 5], [2], [1], [4], [3, 7], [6]],
      [[0], [5], [2], [1, 4], [3, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 12 [5, 2, 1, 0, 4, 3, 7, 6] = out488) = true) ∧
    (decide (fastSearch 6 12 [0, 1, 2, 5, 4, 7, 6, 3] = out489) = true) := by decide +kernel

theorem checked485 : fastSearch 6 11 [5, 0, 2, 1, 4, 7, 3, 6] = out485 :=
  of_decide_eq_true checkedBatch485.1

theorem checked486 : fastSearch 6 11 [0, 5, 2, 4, 1, 7, 3, 6] = out486 :=
  of_decide_eq_true checkedBatch485.2.1

theorem next487 : fastNext 6 [0, 5, 2, 1, 4, 3, 7, 6] = [[[0, 5], [2], [1, 4], [3], [7], [6]], [[0, 5], [2], [1], [4], [3, 7], [6]], [[0], [5], [2], [1, 4], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch485.2.2.1

theorem checked488 : fastSearch 6 12 [5, 2, 1, 0, 4, 3, 7, 6] = out488 :=
  of_decide_eq_true checkedBatch485.2.2.2.1

theorem checked489 : fastSearch 6 12 [0, 1, 2, 5, 4, 7, 6, 3] = out489 :=
  of_decide_eq_true checkedBatch485.2.2.2.2

def out490 : List Schedule := []

def out491 : List Schedule := []

def out492 : List Schedule := []

def out493 : List Schedule := []

private theorem checkedBatch490 :
    (decide (fastSearch 6 12 [2, 1, 0, 5, 4, 7, 6, 3] = out490) = true) ∧
    (decide (fastSearch 6 12 [1, 0, 5, 2, 4, 7, 6, 3] = out491) = true) ∧
    (decide (fastSearch 6 12 [0, 5, 2, 1, 4, 7, 6, 3] = out492) = true) ∧
    (decide (fastSearch 6 12 [5, 2, 1, 0, 4, 7, 6, 3] = out493) = true) ∧
    (decide (fastNext 6 [0, 1, 2, 5, 4, 3, 6, 7] = [[[0, 1, 2], [5], [4], [3], [6], [7]],
      [[0, 1], [2, 5], [4], [3], [6], [7]],
      [[0], [1, 2, 5], [4], [3], [6], [7]],
      [[0, 1, 2], [5], [4], [3, 6], [7]],
      [[0], [1, 2, 5], [4], [3, 6], [7]],
      [[0, 1, 2, 5], [4], [3, 6], [7]],
      [[0, 1, 2], [5], [4], [3], [6, 7]],
      [[0], [1, 2, 5], [4], [3], [6, 7]],
      [[0, 1, 2, 5], [4], [3], [6, 7]],
      [[0], [1], [2], [5], [4], [3, 6, 7]],
      [[0, 1, 2], [5], [4], [3, 6, 7]],
      [[0, 1], [2, 5], [4], [3, 6, 7]],
      [[0], [1, 2, 5], [4], [3, 6, 7]],
      [[0, 1, 2, 5], [4], [3, 6, 7]]]) = true) := by decide +kernel

theorem checked490 : fastSearch 6 12 [2, 1, 0, 5, 4, 7, 6, 3] = out490 :=
  of_decide_eq_true checkedBatch490.1

theorem checked491 : fastSearch 6 12 [1, 0, 5, 2, 4, 7, 6, 3] = out491 :=
  of_decide_eq_true checkedBatch490.2.1

theorem checked492 : fastSearch 6 12 [0, 5, 2, 1, 4, 7, 6, 3] = out492 :=
  of_decide_eq_true checkedBatch490.2.2.1

theorem checked493 : fastSearch 6 12 [5, 2, 1, 0, 4, 7, 6, 3] = out493 :=
  of_decide_eq_true checkedBatch490.2.2.2.1

theorem next494 : fastNext 6 [0, 1, 2, 5, 4, 3, 6, 7] = [[[0, 1, 2], [5], [4], [3], [6], [7]], [[0, 1], [2, 5], [4], [3], [6], [7]], [[0], [1, 2, 5], [4], [3], [6], [7]], [[0, 1, 2], [5], [4], [3, 6], [7]], [[0], [1, 2, 5], [4], [3, 6], [7]], [[0, 1, 2, 5], [4], [3, 6], [7]], [[0, 1, 2], [5], [4], [3], [6, 7]], [[0], [1, 2, 5], [4], [3], [6, 7]], [[0, 1, 2, 5], [4], [3], [6, 7]], [[0], [1], [2], [5], [4], [3, 6, 7]], [[0, 1, 2], [5], [4], [3, 6, 7]], [[0, 1], [2, 5], [4], [3, 6, 7]], [[0], [1, 2, 5], [4], [3, 6, 7]], [[0, 1, 2, 5], [4], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch490.2.2.2.2

def out495 : List Schedule := []

def out496 : List Schedule := []

def out497 : List Schedule := []

def out498 : List Schedule := []

def out499 : List Schedule := []

private theorem checkedBatch495 :
    (decide (fastSearch 6 13 [2, 1, 0, 5, 4, 3, 6, 7] = out495) = true) ∧
    (decide (fastSearch 6 13 [0, 5, 4, 3, 2, 1, 6, 7] = out496) = true) ∧
    (decide (fastSearch 6 13 [5, 4, 3, 2, 1, 0, 6, 7] = out497) = true) ∧
    (decide (fastSearch 6 13 [2, 1, 0, 3, 4, 6, 5, 7] = out498) = true) ∧
    (decide (fastSearch 6 13 [0, 3, 2, 1, 4, 6, 5, 7] = out499) = true) := by decide +kernel

theorem checked495 : fastSearch 6 13 [2, 1, 0, 5, 4, 3, 6, 7] = out495 :=
  of_decide_eq_true checkedBatch495.1

theorem checked496 : fastSearch 6 13 [0, 5, 4, 3, 2, 1, 6, 7] = out496 :=
  of_decide_eq_true checkedBatch495.2.1

theorem checked497 : fastSearch 6 13 [5, 4, 3, 2, 1, 0, 6, 7] = out497 :=
  of_decide_eq_true checkedBatch495.2.2.1

theorem checked498 : fastSearch 6 13 [2, 1, 0, 3, 4, 6, 5, 7] = out498 :=
  of_decide_eq_true checkedBatch495.2.2.2.1

theorem checked499 : fastSearch 6 13 [0, 3, 2, 1, 4, 6, 5, 7] = out499 :=
  of_decide_eq_true checkedBatch495.2.2.2.2

end MarkedDeterminantCoverage6
