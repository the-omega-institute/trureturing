/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction27
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction27.checked540
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out540 : List Schedule := []

def out541 : List Schedule := []

def out542 : List Schedule := []

def out544 : List Schedule := []

private theorem checkedBatch540 :
    (decide (fastSearch 7 11 [2, 4, 0, 1, 7, 6, 5, 3] = out540) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 4, 7, 6, 5, 3, 1] = out541) = true) ∧
    (decide (fastSearch 7 11 [2, 4, 0, 7, 6, 5, 3, 1] = out542) = true) ∧
    (decide (fastNext 7 [2, 0, 4, 1, 3, 5, 6, 7] = [[[2], [0, 4], [1, 3], [5], [6], [7]],
      [[2], [0, 4], [1], [3, 5], [6], [7]],
      [[2], [0], [4], [1, 3, 5], [6], [7]],
      [[2], [0, 4], [1], [3], [5, 6], [7]],
      [[2], [0], [4], [1, 3], [5, 6], [7]],
      [[2], [0], [4], [1], [3, 5, 6], [7]],
      [[2], [0], [4], [1, 3, 5], [6, 7]],
      [[2], [0, 4], [1, 3], [5, 6, 7]],
      [[2], [0, 4], [1], [3, 5, 6, 7]],
      [[2], [0], [4], [1, 3, 5, 6, 7]],
      [[2], [0, 4], [1, 3, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 4, 1, 0, 5, 3, 6, 7] = out544) = true) := by decide +kernel

theorem checked540 : fastSearch 7 11 [2, 4, 0, 1, 7, 6, 5, 3] = out540 :=
  of_decide_eq_true checkedBatch540.1

theorem checked541 : fastSearch 7 11 [2, 0, 4, 7, 6, 5, 3, 1] = out541 :=
  of_decide_eq_true checkedBatch540.2.1

theorem checked542 : fastSearch 7 11 [2, 4, 0, 7, 6, 5, 3, 1] = out542 :=
  of_decide_eq_true checkedBatch540.2.2.1

theorem next543 : fastNext 7 [2, 0, 4, 1, 3, 5, 6, 7] = [[[2], [0, 4], [1, 3], [5], [6], [7]], [[2], [0, 4], [1], [3, 5], [6], [7]], [[2], [0], [4], [1, 3, 5], [6], [7]], [[2], [0, 4], [1], [3], [5, 6], [7]], [[2], [0], [4], [1, 3], [5, 6], [7]], [[2], [0], [4], [1], [3, 5, 6], [7]], [[2], [0], [4], [1, 3, 5], [6, 7]], [[2], [0, 4], [1, 3], [5, 6, 7]], [[2], [0, 4], [1], [3, 5, 6, 7]], [[2], [0], [4], [1, 3, 5, 6, 7]], [[2], [0, 4], [1, 3, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch540.2.2.2.1

theorem checked544 : fastSearch 7 11 [2, 4, 1, 0, 5, 3, 6, 7] = out544 :=
  of_decide_eq_true checkedBatch540.2.2.2.2

def out545 : List Schedule := []

def out546 : List Schedule := []

def out547 : List Schedule := []

def out548 : List Schedule := []

private theorem checkedBatch545 :
    (decide (fastSearch 7 11 [2, 0, 5, 4, 1, 3, 6, 7] = out545) = true) ∧
    (decide (fastSearch 7 10 [2, 4, 0, 1, 6, 5, 3, 7] = out546) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 4, 6, 5, 1, 3, 7] = out547) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 4, 6, 5, 1, 7, 3] = out548) = true) ∧
    (decide (fastNext 7 [2, 0, 4, 1, 5, 6, 3, 7] = [[[2], [0, 4], [1, 5], [6], [3], [7]],
      [[2], [0, 4], [1], [5, 6], [3], [7]],
      [[2], [0], [4], [1, 5, 6], [3], [7]],
      [[2], [0], [4], [1, 5, 6], [3, 7]]]) = true) := by decide +kernel

theorem checked545 : fastSearch 7 11 [2, 0, 5, 4, 1, 3, 6, 7] = out545 :=
  of_decide_eq_true checkedBatch545.1

theorem checked546 : fastSearch 7 10 [2, 4, 0, 1, 6, 5, 3, 7] = out546 :=
  of_decide_eq_true checkedBatch545.2.1

theorem checked547 : fastSearch 7 10 [2, 0, 4, 6, 5, 1, 3, 7] = out547 :=
  of_decide_eq_true checkedBatch545.2.2.1

theorem checked548 : fastSearch 7 10 [2, 0, 4, 6, 5, 1, 7, 3] = out548 :=
  of_decide_eq_true checkedBatch545.2.2.2.1

theorem next549 : fastNext 7 [2, 0, 4, 1, 5, 6, 3, 7] = [[[2], [0, 4], [1, 5], [6], [3], [7]], [[2], [0, 4], [1], [5, 6], [3], [7]], [[2], [0], [4], [1, 5, 6], [3], [7]], [[2], [0], [4], [1, 5, 6], [3, 7]]] :=
  of_decide_eq_true checkedBatch545.2.2.2.2

def out550 : List Schedule := []

def out551 : List Schedule := []

def out552 : List Schedule := []

def out553 : List Schedule := []

def out554 : List Schedule := []

private theorem checkedBatch550 :
    (decide (fastSearch 7 11 [2, 0, 1, 5, 4, 6, 3, 7] = out550) = true) ∧
    (decide (fastSearch 7 11 [2, 4, 1, 0, 5, 3, 7, 6] = out551) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 5, 4, 1, 3, 7, 6] = out552) = true) ∧
    (decide (fastSearch 7 11 [2, 5, 4, 1, 0, 3, 7, 6] = out553) = true) ∧
    (decide (fastSearch 7 11 [2, 4, 1, 0, 5, 7, 6, 3] = out554) = true) := by decide +kernel

theorem checked550 : fastSearch 7 11 [2, 0, 1, 5, 4, 6, 3, 7] = out550 :=
  of_decide_eq_true checkedBatch550.1

theorem checked551 : fastSearch 7 11 [2, 4, 1, 0, 5, 3, 7, 6] = out551 :=
  of_decide_eq_true checkedBatch550.2.1

theorem checked552 : fastSearch 7 11 [2, 0, 5, 4, 1, 3, 7, 6] = out552 :=
  of_decide_eq_true checkedBatch550.2.2.1

theorem checked553 : fastSearch 7 11 [2, 5, 4, 1, 0, 3, 7, 6] = out553 :=
  of_decide_eq_true checkedBatch550.2.2.2.1

theorem checked554 : fastSearch 7 11 [2, 4, 1, 0, 5, 7, 6, 3] = out554 :=
  of_decide_eq_true checkedBatch550.2.2.2.2

def out555 : List Schedule := []

def out556 : List Schedule := []

def out558 : List Schedule := []

def out559 : List Schedule := []

private theorem checkedBatch555 :
    (decide (fastSearch 7 11 [2, 0, 5, 4, 1, 7, 6, 3] = out555) = true) ∧
    (decide (fastSearch 7 11 [2, 5, 4, 1, 0, 7, 6, 3] = out556) = true) ∧
    (decide (fastNext 7 [2, 0, 1, 4, 5, 3, 6, 7] = [[[2], [0, 1, 4], [5], [3], [6], [7]],
      [[2], [0, 1], [4, 5], [3], [6], [7]],
      [[2], [0], [1, 4, 5], [3], [6], [7]],
      [[2], [0, 1], [4], [5], [3, 6], [7]],
      [[2], [0], [1, 4], [5], [3, 6], [7]],
      [[2], [0], [1], [4, 5], [3, 6], [7]],
      [[2], [0, 1, 4], [5], [3], [6, 7]],
      [[2], [0], [1, 4, 5], [3], [6, 7]],
      [[2], [0, 1, 4, 5], [3], [6, 7]],
      [[2], [0, 1, 4], [5], [3, 6, 7]],
      [[2], [0, 1], [4, 5], [3, 6, 7]],
      [[2], [0], [1, 4, 5], [3, 6, 7]],
      [[2], [0, 1, 4, 5], [3, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [4, 2, 0, 1, 5, 3, 6, 7] = out558) = true) ∧
    (decide (fastSearch 7 10 [2, 5, 4, 0, 1, 3, 6, 7] = out559) = true) := by decide +kernel

theorem checked555 : fastSearch 7 11 [2, 0, 5, 4, 1, 7, 6, 3] = out555 :=
  of_decide_eq_true checkedBatch555.1

theorem checked556 : fastSearch 7 11 [2, 5, 4, 1, 0, 7, 6, 3] = out556 :=
  of_decide_eq_true checkedBatch555.2.1

theorem next557 : fastNext 7 [2, 0, 1, 4, 5, 3, 6, 7] = [[[2], [0, 1, 4], [5], [3], [6], [7]], [[2], [0, 1], [4, 5], [3], [6], [7]], [[2], [0], [1, 4, 5], [3], [6], [7]], [[2], [0, 1], [4], [5], [3, 6], [7]], [[2], [0], [1, 4], [5], [3, 6], [7]], [[2], [0], [1], [4, 5], [3, 6], [7]], [[2], [0, 1, 4], [5], [3], [6, 7]], [[2], [0], [1, 4, 5], [3], [6, 7]], [[2], [0, 1, 4, 5], [3], [6, 7]], [[2], [0, 1, 4], [5], [3, 6, 7]], [[2], [0, 1], [4, 5], [3, 6, 7]], [[2], [0], [1, 4, 5], [3, 6, 7]], [[2], [0, 1, 4, 5], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch555.2.2.1

theorem checked558 : fastSearch 7 11 [4, 2, 0, 1, 5, 3, 6, 7] = out558 :=
  of_decide_eq_true checkedBatch555.2.2.2.1

theorem checked559 : fastSearch 7 10 [2, 5, 4, 0, 1, 3, 6, 7] = out559 :=
  of_decide_eq_true checkedBatch555.2.2.2.2

end MarkedDeterminantCoverage7
