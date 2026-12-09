/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction24
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction24.checked480
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out480 : List Schedule := []

def out481 : List Schedule := []

def out482 : List Schedule := []

def out483 : List Schedule := []

private theorem checkedBatch480 :
    (decide (fastSearch 7 10 [4, 2, 3, 0, 1, 7, 6, 5] = out480) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 0, 3, 7, 6, 5, 1] = out481) = true) ∧
    (decide (fastSearch 7 10 [2, 4, 3, 0, 7, 6, 5, 1] = out482) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 3, 0, 7, 6, 5, 1] = out483) = true) ∧
    (decide (fastNext 7 [2, 4, 0, 3, 1, 5, 6, 7] = [[[2, 4], [0, 3], [1], [5], [6], [7]],
      [[2, 4], [0], [3], [1, 5], [6], [7]],
      [[2], [4], [0, 3], [1, 5], [6], [7]],
      [[2, 4], [0], [3], [1], [5, 6], [7]],
      [[2], [4], [0, 3], [1], [5, 6], [7]],
      [[2], [4], [0], [3], [1, 5, 6], [7]],
      [[2, 4], [0, 3], [1, 5, 6], [7]],
      [[2, 4], [0, 3], [1, 5], [6, 7]],
      [[2, 4], [0, 3], [1], [5, 6, 7]],
      [[2, 4], [0], [3], [1, 5, 6, 7]],
      [[2], [4], [0, 3], [1, 5, 6, 7]],
      [[2, 4], [0, 3], [1, 5, 6, 7]]]) = true) := by decide +kernel

theorem checked480 : fastSearch 7 10 [4, 2, 3, 0, 1, 7, 6, 5] = out480 :=
  of_decide_eq_true checkedBatch480.1

theorem checked481 : fastSearch 7 10 [4, 2, 0, 3, 7, 6, 5, 1] = out481 :=
  of_decide_eq_true checkedBatch480.2.1

theorem checked482 : fastSearch 7 10 [2, 4, 3, 0, 7, 6, 5, 1] = out482 :=
  of_decide_eq_true checkedBatch480.2.2.1

theorem checked483 : fastSearch 7 10 [4, 2, 3, 0, 7, 6, 5, 1] = out483 :=
  of_decide_eq_true checkedBatch480.2.2.2.1

theorem next484 : fastNext 7 [2, 4, 0, 3, 1, 5, 6, 7] = [[[2, 4], [0, 3], [1], [5], [6], [7]], [[2, 4], [0], [3], [1, 5], [6], [7]], [[2], [4], [0, 3], [1, 5], [6], [7]], [[2, 4], [0], [3], [1], [5, 6], [7]], [[2], [4], [0, 3], [1], [5, 6], [7]], [[2], [4], [0], [3], [1, 5, 6], [7]], [[2, 4], [0, 3], [1, 5, 6], [7]], [[2, 4], [0, 3], [1, 5], [6, 7]], [[2, 4], [0, 3], [1], [5, 6, 7]], [[2, 4], [0], [3], [1, 5, 6, 7]], [[2], [4], [0, 3], [1, 5, 6, 7]], [[2, 4], [0, 3], [1, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch480.2.2.2.2

def out485 : List Schedule := []

def out486 : List Schedule := []

def out487 : List Schedule := []

def out488 : List Schedule := []

def out489 : List Schedule := []

private theorem checkedBatch485 :
    (decide (fastSearch 7 10 [4, 2, 1, 0, 5, 3, 6, 7] = out485) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 0, 5, 1, 3, 6, 7] = out486) = true) ∧
    (decide (fastSearch 7 10 [2, 4, 5, 1, 0, 3, 6, 7] = out487) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 0, 1, 5, 6, 3, 7] = out488) = true) ∧
    (decide (fastSearch 7 9 [4, 2, 5, 0, 1, 6, 3, 7] = out489) = true) := by decide +kernel

theorem checked485 : fastSearch 7 10 [4, 2, 1, 0, 5, 3, 6, 7] = out485 :=
  of_decide_eq_true checkedBatch485.1

theorem checked486 : fastSearch 7 10 [4, 2, 0, 5, 1, 3, 6, 7] = out486 :=
  of_decide_eq_true checkedBatch485.2.1

theorem checked487 : fastSearch 7 10 [2, 4, 5, 1, 0, 3, 6, 7] = out487 :=
  of_decide_eq_true checkedBatch485.2.2.1

theorem checked488 : fastSearch 7 10 [4, 2, 0, 1, 5, 6, 3, 7] = out488 :=
  of_decide_eq_true checkedBatch485.2.2.2.1

theorem checked489 : fastSearch 7 9 [4, 2, 5, 0, 1, 6, 3, 7] = out489 :=
  of_decide_eq_true checkedBatch485.2.2.2.2

def out490 : List Schedule := []

def out491 : List Schedule := []

def out492 : List Schedule := []

def out493 : List Schedule := []

def out494 : List Schedule := []

private theorem checkedBatch490 :
    (decide (fastSearch 7 9 [4, 2, 0, 5, 6, 1, 3, 7] = out490) = true) ∧
    (decide (fastSearch 7 8 [5, 4, 2, 0, 6, 1, 3, 7] = out491) = true) ∧
    (decide (fastSearch 7 8 [4, 2, 5, 6, 0, 1, 3, 7] = out492) = true) ∧
    (decide (fastSearch 7 8 [2, 5, 4, 6, 0, 1, 3, 7] = out493) = true) ∧
    (decide (fastSearch 7 8 [4, 2, 5, 0, 6, 3, 1, 7] = out494) = true) := by decide +kernel

theorem checked490 : fastSearch 7 9 [4, 2, 0, 5, 6, 1, 3, 7] = out490 :=
  of_decide_eq_true checkedBatch490.1

theorem checked491 : fastSearch 7 8 [5, 4, 2, 0, 6, 1, 3, 7] = out491 :=
  of_decide_eq_true checkedBatch490.2.1

theorem checked492 : fastSearch 7 8 [4, 2, 5, 6, 0, 1, 3, 7] = out492 :=
  of_decide_eq_true checkedBatch490.2.2.1

theorem checked493 : fastSearch 7 8 [2, 5, 4, 6, 0, 1, 3, 7] = out493 :=
  of_decide_eq_true checkedBatch490.2.2.2.1

theorem checked494 : fastSearch 7 8 [4, 2, 5, 0, 6, 3, 1, 7] = out494 :=
  of_decide_eq_true checkedBatch490.2.2.2.2

def out495 : List Schedule := []

def out496 : List Schedule := []

def out497 : List Schedule := []

def out498 : List Schedule := []

def out499 : List Schedule := []

private theorem checkedBatch495 :
    (decide (fastSearch 7 8 [2, 5, 4, 0, 6, 3, 1, 7] = out495) = true) ∧
    (decide (fastSearch 7 8 [2, 4, 5, 6, 0, 3, 1, 7] = out496) = true) ∧
    (decide (fastSearch 7 8 [5, 4, 2, 6, 0, 3, 1, 7] = out497) = true) ∧
    (decide (fastSearch 7 8 [5, 4, 2, 0, 6, 1, 7, 3] = out498) = true) ∧
    (decide (fastSearch 7 8 [5, 4, 2, 0, 6, 7, 3, 1] = out499) = true) := by decide +kernel

theorem checked495 : fastSearch 7 8 [2, 5, 4, 0, 6, 3, 1, 7] = out495 :=
  of_decide_eq_true checkedBatch495.1

theorem checked496 : fastSearch 7 8 [2, 4, 5, 6, 0, 3, 1, 7] = out496 :=
  of_decide_eq_true checkedBatch495.2.1

theorem checked497 : fastSearch 7 8 [5, 4, 2, 6, 0, 3, 1, 7] = out497 :=
  of_decide_eq_true checkedBatch495.2.2.1

theorem checked498 : fastSearch 7 8 [5, 4, 2, 0, 6, 1, 7, 3] = out498 :=
  of_decide_eq_true checkedBatch495.2.2.2.1

theorem checked499 : fastSearch 7 8 [5, 4, 2, 0, 6, 7, 3, 1] = out499 :=
  of_decide_eq_true checkedBatch495.2.2.2.2

end MarkedDeterminantCoverage7
