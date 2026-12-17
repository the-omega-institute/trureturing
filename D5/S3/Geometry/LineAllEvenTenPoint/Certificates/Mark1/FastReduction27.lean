/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction27
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction27.next540
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out541 : List Schedule := []

def out542 : List Schedule := []

def out543 : List Schedule := []

def out544 : List Schedule := []

private theorem checkedBatch540 :
    (decide (fastNext 1 [0, 1, 4, 2, 3, 7, 5, 6] = [[[0, 1, 4], [2], [3], [7], [5], [6]],
      [[0], [1], [4], [2, 3, 7], [5], [6]],
      [[0, 1], [4], [2, 3, 7], [5], [6]],
      [[0], [1, 4], [2, 3, 7], [5], [6]],
      [[0, 1, 4], [2, 3, 7], [5], [6]],
      [[0], [1], [4], [2, 3], [7], [5, 6]],
      [[0, 1, 4], [2, 3], [7], [5, 6]],
      [[0], [1], [4], [2], [3, 7], [5, 6]],
      [[0, 1, 4], [2], [3, 7], [5, 6]],
      [[0, 1, 4], [2, 3, 7], [5, 6]]]) = true) ∧
    (decide (fastSearch 1 12 [4, 2, 1, 0, 3, 7, 5, 6] = out541) = true) ∧
    (decide (fastSearch 1 11 [2, 1, 0, 4, 7, 5, 3, 6] = out542) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 7, 4, 2, 5, 3, 6] = out543) = true) ∧
    (decide (fastSearch 1 11 [1, 0, 7, 4, 2, 5, 3, 6] = out544) = true) := by decide +kernel

theorem next540 : fastNext 1 [0, 1, 4, 2, 3, 7, 5, 6] = [[[0, 1, 4], [2], [3], [7], [5], [6]], [[0], [1], [4], [2, 3, 7], [5], [6]], [[0, 1], [4], [2, 3, 7], [5], [6]], [[0], [1, 4], [2, 3, 7], [5], [6]], [[0, 1, 4], [2, 3, 7], [5], [6]], [[0], [1], [4], [2, 3], [7], [5, 6]], [[0, 1, 4], [2, 3], [7], [5, 6]], [[0], [1], [4], [2], [3, 7], [5, 6]], [[0, 1, 4], [2], [3, 7], [5, 6]], [[0, 1, 4], [2, 3, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch540.1

theorem checked541 : fastSearch 1 12 [4, 2, 1, 0, 3, 7, 5, 6] = out541 :=
  of_decide_eq_true checkedBatch540.2.1

theorem checked542 : fastSearch 1 11 [2, 1, 0, 4, 7, 5, 3, 6] = out542 :=
  of_decide_eq_true checkedBatch540.2.2.1

theorem checked543 : fastSearch 1 11 [0, 1, 7, 4, 2, 5, 3, 6] = out543 :=
  of_decide_eq_true checkedBatch540.2.2.2.1

theorem checked544 : fastSearch 1 11 [1, 0, 7, 4, 2, 5, 3, 6] = out544 :=
  of_decide_eq_true checkedBatch540.2.2.2.2

def out545 : List Schedule := []

def out546 : List Schedule := []

def out547 : List Schedule := []

def out548 : List Schedule := []

def out549 : List Schedule := []

private theorem checkedBatch545 :
    (decide (fastSearch 1 11 [7, 4, 2, 1, 0, 5, 3, 6] = out545) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 4, 2, 7, 5, 6, 3] = out546) = true) ∧
    (decide (fastSearch 1 11 [4, 2, 1, 0, 7, 5, 6, 3] = out547) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 2, 7, 4, 5, 6, 3] = out548) = true) ∧
    (decide (fastSearch 1 11 [2, 1, 0, 7, 4, 5, 6, 3] = out549) = true) := by decide +kernel

theorem checked545 : fastSearch 1 11 [7, 4, 2, 1, 0, 5, 3, 6] = out545 :=
  of_decide_eq_true checkedBatch545.1

theorem checked546 : fastSearch 1 11 [0, 1, 4, 2, 7, 5, 6, 3] = out546 :=
  of_decide_eq_true checkedBatch545.2.1

theorem checked547 : fastSearch 1 11 [4, 2, 1, 0, 7, 5, 6, 3] = out547 :=
  of_decide_eq_true checkedBatch545.2.2.1

theorem checked548 : fastSearch 1 11 [0, 1, 2, 7, 4, 5, 6, 3] = out548 :=
  of_decide_eq_true checkedBatch545.2.2.2.1

theorem checked549 : fastSearch 1 11 [2, 1, 0, 7, 4, 5, 6, 3] = out549 :=
  of_decide_eq_true checkedBatch545.2.2.2.2

def out550 : List Schedule := []

def out551 : List Schedule := []

def out553 : List Schedule := []

def out554 : List Schedule := []

private theorem checkedBatch550 :
    (decide (fastSearch 1 11 [0, 7, 4, 2, 1, 5, 6, 3] = out550) = true) ∧
    (decide (fastSearch 1 11 [7, 4, 2, 1, 0, 5, 6, 3] = out551) = true) ∧
    (decide (fastNext 1 [0, 1, 2, 4, 7, 5, 3, 6] = [[[0, 1, 2], [4], [7], [5], [3], [6]],
      [[0], [1], [2, 4, 7], [5], [3], [6]],
      [[0, 1], [2, 4, 7], [5], [3], [6]],
      [[0, 1, 2, 4, 7], [5], [3], [6]],
      [[0], [1], [2, 4], [7], [5], [3, 6]],
      [[0, 1, 2, 4], [7], [5], [3, 6]],
      [[0], [1], [2], [4, 7], [5], [3, 6]],
      [[0, 1, 2], [4, 7], [5], [3, 6]],
      [[0], [1, 2, 4, 7], [5], [3, 6]],
      [[0, 1, 2, 4, 7], [5], [3, 6]]]) = true) ∧
    (decide (fastSearch 1 11 [1, 4, 2, 0, 7, 5, 3, 6] = out553) = true) ∧
    (decide (fastSearch 1 11 [1, 2, 0, 7, 4, 5, 3, 6] = out554) = true) := by decide +kernel

theorem checked550 : fastSearch 1 11 [0, 7, 4, 2, 1, 5, 6, 3] = out550 :=
  of_decide_eq_true checkedBatch550.1

theorem checked551 : fastSearch 1 11 [7, 4, 2, 1, 0, 5, 6, 3] = out551 :=
  of_decide_eq_true checkedBatch550.2.1

theorem next552 : fastNext 1 [0, 1, 2, 4, 7, 5, 3, 6] = [[[0, 1, 2], [4], [7], [5], [3], [6]], [[0], [1], [2, 4, 7], [5], [3], [6]], [[0, 1], [2, 4, 7], [5], [3], [6]], [[0, 1, 2, 4, 7], [5], [3], [6]], [[0], [1], [2, 4], [7], [5], [3, 6]], [[0, 1, 2, 4], [7], [5], [3, 6]], [[0], [1], [2], [4, 7], [5], [3, 6]], [[0, 1, 2], [4, 7], [5], [3, 6]], [[0], [1, 2, 4, 7], [5], [3, 6]], [[0, 1, 2, 4, 7], [5], [3, 6]]] :=
  of_decide_eq_true checkedBatch550.2.2.1

theorem checked553 : fastSearch 1 11 [1, 4, 2, 0, 7, 5, 3, 6] = out553 :=
  of_decide_eq_true checkedBatch550.2.2.2.1

theorem checked554 : fastSearch 1 11 [1, 2, 0, 7, 4, 5, 3, 6] = out554 :=
  of_decide_eq_true checkedBatch550.2.2.2.2

def out555 : List Schedule := []

def out556 : List Schedule := []

def out557 : List Schedule := []

def out559 : List Schedule := []

private theorem checkedBatch555 :
    (decide (fastSearch 1 11 [1, 2, 0, 4, 7, 5, 6, 3] = out555) = true) ∧
    (decide (fastSearch 1 11 [1, 0, 4, 2, 7, 5, 6, 3] = out556) = true) ∧
    (decide (fastSearch 1 11 [1, 0, 2, 7, 4, 5, 6, 3] = out557) = true) ∧
    (decide (fastNext 1 [1, 0, 2, 4, 7, 5, 3, 6] = [[[1], [0, 2, 4], [7], [5], [3], [6]],
      [[1], [0, 2], [4, 7], [5], [3], [6]],
      [[1], [0], [2, 4, 7], [5], [3], [6]],
      [[1], [0, 2], [4], [7], [5], [3, 6]],
      [[1], [0], [2, 4], [7], [5], [3, 6]],
      [[1], [0], [2], [4, 7], [5], [3, 6]]]) = true) ∧
    (decide (fastSearch 1 12 [0, 2, 1, 4, 7, 5, 3, 6] = out559) = true) := by decide +kernel

theorem checked555 : fastSearch 1 11 [1, 2, 0, 4, 7, 5, 6, 3] = out555 :=
  of_decide_eq_true checkedBatch555.1

theorem checked556 : fastSearch 1 11 [1, 0, 4, 2, 7, 5, 6, 3] = out556 :=
  of_decide_eq_true checkedBatch555.2.1

theorem checked557 : fastSearch 1 11 [1, 0, 2, 7, 4, 5, 6, 3] = out557 :=
  of_decide_eq_true checkedBatch555.2.2.1

theorem next558 : fastNext 1 [1, 0, 2, 4, 7, 5, 3, 6] = [[[1], [0, 2, 4], [7], [5], [3], [6]], [[1], [0, 2], [4, 7], [5], [3], [6]], [[1], [0], [2, 4, 7], [5], [3], [6]], [[1], [0, 2], [4], [7], [5], [3, 6]], [[1], [0], [2, 4], [7], [5], [3, 6]], [[1], [0], [2], [4, 7], [5], [3, 6]]] :=
  of_decide_eq_true checkedBatch555.2.2.2.1

theorem checked559 : fastSearch 1 12 [0, 2, 1, 4, 7, 5, 3, 6] = out559 :=
  of_decide_eq_true checkedBatch555.2.2.2.2

end MarkedDeterminantCoverage1
