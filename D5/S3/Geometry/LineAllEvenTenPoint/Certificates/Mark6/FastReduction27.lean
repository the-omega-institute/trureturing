/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction27
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction27.checked540
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out540 : List Schedule := []

def out541 : List Schedule := []

def out543 : List Schedule := []

def out544 : List Schedule := []

private theorem checkedBatch540 :
    (decide (fastSearch 6 12 [2, 1, 0, 3, 7, 5, 4, 6] = out540) = true) ∧
    (decide (fastSearch 6 12 [2, 1, 7, 5, 4, 3, 0, 6] = out541) = true) ∧
    (decide (fastNext 6 [2, 1, 0, 3, 4, 5, 7, 6] = [[[2], [1], [0, 3, 4], [5], [7], [6]],
      [[2], [1], [0, 3], [4, 5], [7], [6]],
      [[2], [1], [0], [3, 4, 5], [7], [6]],
      [[2], [1], [0, 3], [4], [5, 7], [6]],
      [[2], [1], [0], [3, 4], [5, 7], [6]],
      [[2], [1], [0], [3], [4, 5, 7], [6]],
      [[2], [1], [0, 3, 4, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 11 [3, 2, 0, 4, 5, 1, 7, 6] = out543) = true) ∧
    (decide (fastSearch 6 10 [3, 4, 0, 5, 2, 1, 7, 6] = out544) = true) := by decide +kernel

theorem checked540 : fastSearch 6 12 [2, 1, 0, 3, 7, 5, 4, 6] = out540 :=
  of_decide_eq_true checkedBatch540.1

theorem checked541 : fastSearch 6 12 [2, 1, 7, 5, 4, 3, 0, 6] = out541 :=
  of_decide_eq_true checkedBatch540.2.1

theorem next542 : fastNext 6 [2, 1, 0, 3, 4, 5, 7, 6] = [[[2], [1], [0, 3, 4], [5], [7], [6]], [[2], [1], [0, 3], [4, 5], [7], [6]], [[2], [1], [0], [3, 4, 5], [7], [6]], [[2], [1], [0, 3], [4], [5, 7], [6]], [[2], [1], [0], [3, 4], [5, 7], [6]], [[2], [1], [0], [3], [4, 5, 7], [6]], [[2], [1], [0, 3, 4, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch540.2.2.1

theorem checked543 : fastSearch 6 11 [3, 2, 0, 4, 5, 1, 7, 6] = out543 :=
  of_decide_eq_true checkedBatch540.2.2.2.1

theorem checked544 : fastSearch 6 10 [3, 4, 0, 5, 2, 1, 7, 6] = out544 :=
  of_decide_eq_true checkedBatch540.2.2.2.2

def out545 : List Schedule := []

def out546 : List Schedule := []

def out548 : List Schedule := []

def out549 : List Schedule := []

private theorem checkedBatch545 :
    (decide (fastSearch 6 10 [3, 4, 0, 2, 5, 7, 1, 6] = out545) = true) ∧
    (decide (fastSearch 6 10 [3, 0, 4, 5, 2, 7, 1, 6] = out546) = true) ∧
    (decide (fastNext 6 [3, 0, 4, 2, 5, 1, 7, 6] = [[[3], [0, 4], [2, 5], [1], [7], [6]],
      [[3], [0, 4], [2], [5], [1, 7], [6]],
      [[3], [0], [4], [2, 5], [1, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 11 [3, 2, 0, 4, 1, 7, 5, 6] = out548) = true) ∧
    (decide (fastSearch 6 11 [3, 0, 4, 2, 1, 7, 5, 6] = out549) = true) := by decide +kernel

theorem checked545 : fastSearch 6 10 [3, 4, 0, 2, 5, 7, 1, 6] = out545 :=
  of_decide_eq_true checkedBatch545.1

theorem checked546 : fastSearch 6 10 [3, 0, 4, 5, 2, 7, 1, 6] = out546 :=
  of_decide_eq_true checkedBatch545.2.1

theorem next547 : fastNext 6 [3, 0, 4, 2, 5, 1, 7, 6] = [[[3], [0, 4], [2, 5], [1], [7], [6]], [[3], [0, 4], [2], [5], [1, 7], [6]], [[3], [0], [4], [2, 5], [1, 7], [6]]] :=
  of_decide_eq_true checkedBatch545.2.2.1

theorem checked548 : fastSearch 6 11 [3, 2, 0, 4, 1, 7, 5, 6] = out548 :=
  of_decide_eq_true checkedBatch545.2.2.2.1

theorem checked549 : fastSearch 6 11 [3, 0, 4, 2, 1, 7, 5, 6] = out549 :=
  of_decide_eq_true checkedBatch545.2.2.2.2

def out550 : List Schedule := []

def out551 : List Schedule := []

def out553 : List Schedule := []

def out554 : List Schedule := []

private theorem checkedBatch550 :
    (decide (fastSearch 6 11 [3, 0, 2, 4, 7, 5, 1, 6] = out550) = true) ∧
    (decide (fastSearch 6 11 [3, 4, 2, 0, 7, 5, 1, 6] = out551) = true) ∧
    (decide (fastNext 6 [3, 0, 2, 4, 1, 5, 7, 6] = [[[3], [0, 2, 4], [1], [5], [7], [6]],
      [[3], [0, 2], [4], [1, 5], [7], [6]],
      [[3], [0], [2, 4], [1, 5], [7], [6]],
      [[3], [0, 2], [4], [1], [5, 7], [6]],
      [[3], [0], [2, 4], [1], [5, 7], [6]],
      [[3], [0], [2], [4], [1, 5, 7], [6]],
      [[3], [0, 2, 4], [1, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 11 [3, 2, 0, 5, 1, 4, 7, 6] = out553) = true) ∧
    (decide (fastSearch 6 11 [3, 2, 0, 1, 5, 7, 4, 6] = out554) = true) := by decide +kernel

theorem checked550 : fastSearch 6 11 [3, 0, 2, 4, 7, 5, 1, 6] = out550 :=
  of_decide_eq_true checkedBatch550.1

theorem checked551 : fastSearch 6 11 [3, 4, 2, 0, 7, 5, 1, 6] = out551 :=
  of_decide_eq_true checkedBatch550.2.1

theorem next552 : fastNext 6 [3, 0, 2, 4, 1, 5, 7, 6] = [[[3], [0, 2, 4], [1], [5], [7], [6]], [[3], [0, 2], [4], [1, 5], [7], [6]], [[3], [0], [2, 4], [1, 5], [7], [6]], [[3], [0, 2], [4], [1], [5, 7], [6]], [[3], [0], [2, 4], [1], [5, 7], [6]], [[3], [0], [2], [4], [1, 5, 7], [6]], [[3], [0, 2, 4], [1, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch550.2.2.1

theorem checked553 : fastSearch 6 11 [3, 2, 0, 5, 1, 4, 7, 6] = out553 :=
  of_decide_eq_true checkedBatch550.2.2.2.1

theorem checked554 : fastSearch 6 11 [3, 2, 0, 1, 5, 7, 4, 6] = out554 :=
  of_decide_eq_true checkedBatch550.2.2.2.2

def out555 : List Schedule := []

def out557 : List Schedule := []

def out558 : List Schedule := []

def out559 : List Schedule := []

private theorem checkedBatch555 :
    (decide (fastSearch 6 11 [3, 0, 2, 5, 1, 7, 4, 6] = out555) = true) ∧
    (decide (fastNext 6 [3, 0, 2, 1, 5, 4, 7, 6] = [[[3], [0, 2], [1, 5], [4], [7], [6]],
      [[3], [0, 2], [1], [5], [4, 7], [6]],
      [[3], [0], [2], [1, 5], [4, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 11 [3, 2, 0, 1, 7, 4, 5, 6] = out557) = true) ∧
    (decide (fastSearch 6 11 [3, 0, 2, 7, 4, 1, 5, 6] = out558) = true) ∧
    (decide (fastSearch 6 11 [3, 0, 2, 7, 4, 1, 6, 5] = out559) = true) := by decide +kernel

theorem checked555 : fastSearch 6 11 [3, 0, 2, 5, 1, 7, 4, 6] = out555 :=
  of_decide_eq_true checkedBatch555.1

theorem next556 : fastNext 6 [3, 0, 2, 1, 5, 4, 7, 6] = [[[3], [0, 2], [1, 5], [4], [7], [6]], [[3], [0, 2], [1], [5], [4, 7], [6]], [[3], [0], [2], [1, 5], [4, 7], [6]]] :=
  of_decide_eq_true checkedBatch555.2.1

theorem checked557 : fastSearch 6 11 [3, 2, 0, 1, 7, 4, 5, 6] = out557 :=
  of_decide_eq_true checkedBatch555.2.2.1

theorem checked558 : fastSearch 6 11 [3, 0, 2, 7, 4, 1, 5, 6] = out558 :=
  of_decide_eq_true checkedBatch555.2.2.2.1

theorem checked559 : fastSearch 6 11 [3, 0, 2, 7, 4, 1, 6, 5] = out559 :=
  of_decide_eq_true checkedBatch555.2.2.2.2

end MarkedDeterminantCoverage6
