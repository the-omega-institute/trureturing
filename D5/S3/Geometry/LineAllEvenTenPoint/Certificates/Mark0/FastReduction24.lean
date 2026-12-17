/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction24
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction24.next480
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out481 : List Schedule := []

def out483 : List Schedule := []

def out484 : List Schedule := []

private theorem checkedBatch480 :
    (decide (fastNext 0 [0, 3, 5, 6, 1, 7, 2, 4] = [[[0], [3, 5, 6], [1], [7], [2], [4]],
      [[0], [3, 5], [6], [1, 7], [2], [4]],
      [[0], [3], [5, 6], [1, 7], [2], [4]],
      [[0, 3, 5, 6], [1, 7], [2], [4]],
      [[0], [3, 5], [6], [1], [7], [2, 4]],
      [[0], [3], [5, 6], [1], [7], [2, 4]],
      [[0, 3, 5, 6], [1], [7], [2, 4]],
      [[0], [3], [5], [6], [1, 7], [2, 4]],
      [[0, 3, 5], [6], [1, 7], [2, 4]],
      [[0, 3], [5, 6], [1, 7], [2, 4]],
      [[0], [3, 5, 6], [1, 7], [2, 4]],
      [[0, 3, 5, 6], [1, 7], [2, 4]]]) = true) ∧
    (decide (fastSearch 0 9 [5, 3, 0, 6, 1, 7, 2, 4] = out481) = true) ∧
    (decide (fastNext 0 [0, 3, 5, 1, 6, 2, 7, 4] = [[[0], [3, 5], [1, 6], [2], [7], [4]],
      [[0], [3, 5], [1], [6], [2, 7], [4]],
      [[0], [3], [5], [1, 6], [2, 7], [4]],
      [[0, 3, 5], [1, 6], [2, 7], [4]]]) = true) ∧
    (decide (fastSearch 0 10 [5, 3, 0, 1, 6, 2, 7, 4] = out483) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 3, 6, 2, 1, 7, 4] = out484) = true) := by decide +kernel

theorem next480 : fastNext 0 [0, 3, 5, 6, 1, 7, 2, 4] = [[[0], [3, 5, 6], [1], [7], [2], [4]], [[0], [3, 5], [6], [1, 7], [2], [4]], [[0], [3], [5, 6], [1, 7], [2], [4]], [[0, 3, 5, 6], [1, 7], [2], [4]], [[0], [3, 5], [6], [1], [7], [2, 4]], [[0], [3], [5, 6], [1], [7], [2, 4]], [[0, 3, 5, 6], [1], [7], [2, 4]], [[0], [3], [5], [6], [1, 7], [2, 4]], [[0, 3, 5], [6], [1, 7], [2, 4]], [[0, 3], [5, 6], [1, 7], [2, 4]], [[0], [3, 5, 6], [1, 7], [2, 4]], [[0, 3, 5, 6], [1, 7], [2, 4]]] :=
  of_decide_eq_true checkedBatch480.1

theorem checked481 : fastSearch 0 9 [5, 3, 0, 6, 1, 7, 2, 4] = out481 :=
  of_decide_eq_true checkedBatch480.2.1

theorem next482 : fastNext 0 [0, 3, 5, 1, 6, 2, 7, 4] = [[[0], [3, 5], [1, 6], [2], [7], [4]], [[0], [3, 5], [1], [6], [2, 7], [4]], [[0], [3], [5], [1, 6], [2, 7], [4]], [[0, 3, 5], [1, 6], [2, 7], [4]]] :=
  of_decide_eq_true checkedBatch480.2.2.1

theorem checked483 : fastSearch 0 10 [5, 3, 0, 1, 6, 2, 7, 4] = out483 :=
  of_decide_eq_true checkedBatch480.2.2.2.1

theorem checked484 : fastSearch 0 10 [0, 5, 3, 6, 2, 1, 7, 4] = out484 :=
  of_decide_eq_true checkedBatch480.2.2.2.2

def out485 : List Schedule := []

def out487 : List Schedule := []

def out488 : List Schedule := []

def out489 : List Schedule := []

private theorem checkedBatch485 :
    (decide (fastSearch 0 10 [5, 3, 0, 6, 2, 1, 7, 4] = out485) = true) ∧
    (decide (fastNext 0 [0, 3, 5, 1, 2, 6, 4, 7] = [[[0], [3, 5], [1, 2], [6], [4], [7]],
      [[0], [3, 5], [1], [2, 6], [4], [7]],
      [[0], [3], [5], [1, 2, 6], [4], [7]],
      [[0, 3], [5], [1, 2, 6], [4], [7]],
      [[0, 3, 5], [1, 2, 6], [4], [7]],
      [[0], [3, 5], [1], [2], [6], [4, 7]],
      [[0], [3], [5], [1, 2], [6], [4, 7]],
      [[0, 3, 5], [1, 2], [6], [4, 7]],
      [[0], [3], [5], [1], [2, 6], [4, 7]],
      [[0, 3, 5], [1], [2, 6], [4, 7]],
      [[0], [3, 5], [1, 2, 6], [4, 7]],
      [[0, 3, 5], [1, 2, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 1, 5, 6, 4, 2, 7] = out487) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 1, 5, 6, 4, 2, 7] = out488) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 3, 2, 1, 4, 7, 6] = out489) = true) := by decide +kernel

theorem checked485 : fastSearch 0 10 [5, 3, 0, 6, 2, 1, 7, 4] = out485 :=
  of_decide_eq_true checkedBatch485.1

theorem next486 : fastNext 0 [0, 3, 5, 1, 2, 6, 4, 7] = [[[0], [3, 5], [1, 2], [6], [4], [7]], [[0], [3, 5], [1], [2, 6], [4], [7]], [[0], [3], [5], [1, 2, 6], [4], [7]], [[0, 3], [5], [1, 2, 6], [4], [7]], [[0, 3, 5], [1, 2, 6], [4], [7]], [[0], [3, 5], [1], [2], [6], [4, 7]], [[0], [3], [5], [1, 2], [6], [4, 7]], [[0, 3, 5], [1, 2], [6], [4, 7]], [[0], [3], [5], [1], [2, 6], [4, 7]], [[0, 3, 5], [1], [2, 6], [4, 7]], [[0], [3, 5], [1, 2, 6], [4, 7]], [[0, 3, 5], [1, 2, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch485.2.1

theorem checked487 : fastSearch 0 11 [0, 3, 1, 5, 6, 4, 2, 7] = out487 :=
  of_decide_eq_true checkedBatch485.2.2.1

theorem checked488 : fastSearch 0 11 [3, 0, 1, 5, 6, 4, 2, 7] = out488 :=
  of_decide_eq_true checkedBatch485.2.2.2.1

theorem checked489 : fastSearch 0 10 [0, 5, 3, 2, 1, 4, 7, 6] = out489 :=
  of_decide_eq_true checkedBatch485.2.2.2.2

def out490 : List Schedule := []

def out491 : List Schedule := []

def out492 : List Schedule := []

def out493 : List Schedule := []

def out494 : List Schedule := []

private theorem checkedBatch490 :
    (decide (fastSearch 0 10 [0, 3, 5, 4, 2, 1, 7, 6] = out490) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 5, 4, 2, 1, 7, 6] = out491) = true) ∧
    (decide (fastSearch 0 10 [5, 3, 0, 4, 2, 1, 7, 6] = out492) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 3, 1, 2, 7, 4, 6] = out493) = true) ∧
    (decide (fastSearch 0 10 [5, 3, 0, 2, 1, 7, 4, 6] = out494) = true) := by decide +kernel

theorem checked490 : fastSearch 0 10 [0, 3, 5, 4, 2, 1, 7, 6] = out490 :=
  of_decide_eq_true checkedBatch490.1

theorem checked491 : fastSearch 0 10 [3, 0, 5, 4, 2, 1, 7, 6] = out491 :=
  of_decide_eq_true checkedBatch490.2.1

theorem checked492 : fastSearch 0 10 [5, 3, 0, 4, 2, 1, 7, 6] = out492 :=
  of_decide_eq_true checkedBatch490.2.2.1

theorem checked493 : fastSearch 0 10 [0, 5, 3, 1, 2, 7, 4, 6] = out493 :=
  of_decide_eq_true checkedBatch490.2.2.2.1

theorem checked494 : fastSearch 0 10 [5, 3, 0, 2, 1, 7, 4, 6] = out494 :=
  of_decide_eq_true checkedBatch490.2.2.2.2

def out495 : List Schedule := []

def out496 : List Schedule := []

def out497 : List Schedule := []

def out498 : List Schedule := []

def out499 : List Schedule := []

private theorem checkedBatch495 :
    (decide (fastSearch 0 10 [0, 3, 5, 1, 7, 4, 2, 6] = out495) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 5, 1, 7, 4, 2, 6] = out496) = true) ∧
    (decide (fastSearch 0 10 [5, 3, 0, 1, 7, 4, 2, 6] = out497) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 5, 7, 4, 2, 1, 6] = out498) = true) ∧
    (decide (fastSearch 0 10 [5, 3, 0, 7, 4, 2, 1, 6] = out499) = true) := by decide +kernel

theorem checked495 : fastSearch 0 10 [0, 3, 5, 1, 7, 4, 2, 6] = out495 :=
  of_decide_eq_true checkedBatch495.1

theorem checked496 : fastSearch 0 10 [3, 0, 5, 1, 7, 4, 2, 6] = out496 :=
  of_decide_eq_true checkedBatch495.2.1

theorem checked497 : fastSearch 0 10 [5, 3, 0, 1, 7, 4, 2, 6] = out497 :=
  of_decide_eq_true checkedBatch495.2.2.1

theorem checked498 : fastSearch 0 10 [3, 0, 5, 7, 4, 2, 1, 6] = out498 :=
  of_decide_eq_true checkedBatch495.2.2.2.1

theorem checked499 : fastSearch 0 10 [5, 3, 0, 7, 4, 2, 1, 6] = out499 :=
  of_decide_eq_true checkedBatch495.2.2.2.2

end MarkedDeterminantCoverage0
