/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction29
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction29.next580
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out581 : List Schedule := []

def out582 : List Schedule := []

def out583 : List Schedule := []

def out584 : List Schedule := []

private theorem checkedBatch580 :
    (decide (fastNext 0 [0, 1, 3, 5, 2, 6, 4, 7] = [[[0], [1, 3, 5], [2], [6], [4], [7]],
      [[0], [1, 3], [5], [2, 6], [4], [7]],
      [[0], [1], [3, 5], [2, 6], [4], [7]],
      [[0, 1, 3, 5], [2, 6], [4], [7]],
      [[0], [1, 3], [5], [2], [6], [4, 7]],
      [[0], [1], [3, 5], [2], [6], [4, 7]],
      [[0, 1, 3, 5], [2], [6], [4, 7]],
      [[0], [1], [3], [5], [2, 6], [4, 7]],
      [[0, 1, 3], [5], [2, 6], [4, 7]],
      [[0, 1], [3, 5], [2, 6], [4, 7]],
      [[0], [1, 3, 5], [2, 6], [4, 7]],
      [[0, 1, 3, 5], [2, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 0 12 [3, 1, 0, 5, 2, 6, 4, 7] = out581) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 5, 2, 1, 4, 7, 6] = out582) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 5, 2, 1, 4, 7, 6] = out583) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 3, 7, 1, 2, 4, 6] = out584) = true) := by decide +kernel

theorem next580 : fastNext 0 [0, 1, 3, 5, 2, 6, 4, 7] = [[[0], [1, 3, 5], [2], [6], [4], [7]], [[0], [1, 3], [5], [2, 6], [4], [7]], [[0], [1], [3, 5], [2, 6], [4], [7]], [[0, 1, 3, 5], [2, 6], [4], [7]], [[0], [1, 3], [5], [2], [6], [4, 7]], [[0], [1], [3, 5], [2], [6], [4, 7]], [[0, 1, 3, 5], [2], [6], [4, 7]], [[0], [1], [3], [5], [2, 6], [4, 7]], [[0, 1, 3], [5], [2, 6], [4, 7]], [[0, 1], [3, 5], [2, 6], [4, 7]], [[0], [1, 3, 5], [2, 6], [4, 7]], [[0, 1, 3, 5], [2, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch580.1

theorem checked581 : fastSearch 0 12 [3, 1, 0, 5, 2, 6, 4, 7] = out581 :=
  of_decide_eq_true checkedBatch580.2.1

theorem checked582 : fastSearch 0 11 [0, 3, 5, 2, 1, 4, 7, 6] = out582 :=
  of_decide_eq_true checkedBatch580.2.2.1

theorem checked583 : fastSearch 0 11 [3, 0, 5, 2, 1, 4, 7, 6] = out583 :=
  of_decide_eq_true checkedBatch580.2.2.2.1

theorem checked584 : fastSearch 0 9 [0, 5, 3, 7, 1, 2, 4, 6] = out584 :=
  of_decide_eq_true checkedBatch580.2.2.2.2

def out585 : List Schedule := []

def out586 : List Schedule := []

def out587 : List Schedule := []

def out588 : List Schedule := []

def out589 : List Schedule := []

private theorem checkedBatch585 :
    (decide (fastSearch 0 9 [0, 3, 5, 7, 1, 4, 2, 6] = out585) = true) ∧
    (decide (fastSearch 0 9 [5, 3, 0, 7, 1, 4, 2, 6] = out586) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 3, 1, 7, 2, 6, 4] = out587) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 5, 7, 1, 2, 6, 4] = out588) = true) ∧
    (decide (fastSearch 0 9 [5, 3, 0, 7, 1, 2, 6, 4] = out589) = true) := by decide +kernel

theorem checked585 : fastSearch 0 9 [0, 3, 5, 7, 1, 4, 2, 6] = out585 :=
  of_decide_eq_true checkedBatch585.1

theorem checked586 : fastSearch 0 9 [5, 3, 0, 7, 1, 4, 2, 6] = out586 :=
  of_decide_eq_true checkedBatch585.2.1

theorem checked587 : fastSearch 0 9 [0, 5, 3, 1, 7, 2, 6, 4] = out587 :=
  of_decide_eq_true checkedBatch585.2.2.1

theorem checked588 : fastSearch 0 9 [0, 3, 5, 7, 1, 2, 6, 4] = out588 :=
  of_decide_eq_true checkedBatch585.2.2.2.1

theorem checked589 : fastSearch 0 9 [5, 3, 0, 7, 1, 2, 6, 4] = out589 :=
  of_decide_eq_true checkedBatch585.2.2.2.2

def out590 : List Schedule := []

def out591 : List Schedule := []

def out592 : List Schedule := []

def out593 : List Schedule := []

def out594 : List Schedule := []

private theorem checkedBatch590 :
    (decide (fastSearch 0 9 [0, 3, 5, 1, 7, 6, 4, 2] = out590) = true) ∧
    (decide (fastSearch 0 9 [3, 0, 5, 1, 7, 6, 4, 2] = out591) = true) ∧
    (decide (fastSearch 0 9 [5, 3, 0, 1, 7, 6, 4, 2] = out592) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 3, 7, 1, 6, 4, 2] = out593) = true) ∧
    (decide (fastSearch 0 9 [5, 3, 0, 7, 1, 6, 4, 2] = out594) = true) := by decide +kernel

theorem checked590 : fastSearch 0 9 [0, 3, 5, 1, 7, 6, 4, 2] = out590 :=
  of_decide_eq_true checkedBatch590.1

theorem checked591 : fastSearch 0 9 [3, 0, 5, 1, 7, 6, 4, 2] = out591 :=
  of_decide_eq_true checkedBatch590.2.1

theorem checked592 : fastSearch 0 9 [5, 3, 0, 1, 7, 6, 4, 2] = out592 :=
  of_decide_eq_true checkedBatch590.2.2.1

theorem checked593 : fastSearch 0 9 [0, 5, 3, 7, 1, 6, 4, 2] = out593 :=
  of_decide_eq_true checkedBatch590.2.2.2.1

theorem checked594 : fastSearch 0 9 [5, 3, 0, 7, 1, 6, 4, 2] = out594 :=
  of_decide_eq_true checkedBatch590.2.2.2.2

def out596 : List Schedule := []

def out597 : List Schedule := []

private theorem checkedBatch595 :
    (decide (fastNext 0 [0, 3, 5, 1, 7, 2, 4, 6] = [[[0], [3, 5], [1, 7], [2], [4], [6]],
      [[0], [3, 5], [1], [7], [2, 4], [6]],
      [[0], [3], [5], [1, 7], [2, 4], [6]],
      [[0, 3, 5], [1, 7], [2, 4], [6]],
      [[0], [3, 5], [1], [7], [2], [4, 6]],
      [[0], [3], [5], [1, 7], [2], [4, 6]],
      [[0, 3, 5], [1, 7], [2], [4, 6]],
      [[0], [3], [5], [1], [7], [2, 4, 6]],
      [[0, 3], [5], [1], [7], [2, 4, 6]],
      [[0, 3, 5], [1], [7], [2, 4, 6]],
      [[0], [3, 5], [1, 7], [2, 4, 6]],
      [[0, 3, 5], [1, 7], [2, 4, 6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 1, 5, 7, 2, 6, 4] = out596) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 5, 1, 7, 2, 6, 4] = out597) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 5, 2, 7, 4, 6] = [[[0], [3], [1, 5], [2, 7], [4], [6]],
      [[0], [3], [1, 5], [2], [7], [4, 6]],
      [[0], [3], [1], [5], [2, 7], [4, 6]],
      [[0, 3], [1, 5], [2, 7], [4, 6]]]) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 2, 5, 4, 7, 6] = [[[0], [3], [1, 2, 5], [4], [7], [6]],
      [[0, 3], [1, 2, 5], [4], [7], [6]],
      [[0], [3], [1, 2], [5], [4, 7], [6]],
      [[0], [3], [1], [2, 5], [4, 7], [6]]]) = true) := by decide +kernel

theorem next595 : fastNext 0 [0, 3, 5, 1, 7, 2, 4, 6] = [[[0], [3, 5], [1, 7], [2], [4], [6]], [[0], [3, 5], [1], [7], [2, 4], [6]], [[0], [3], [5], [1, 7], [2, 4], [6]], [[0, 3, 5], [1, 7], [2, 4], [6]], [[0], [3, 5], [1], [7], [2], [4, 6]], [[0], [3], [5], [1, 7], [2], [4, 6]], [[0, 3, 5], [1, 7], [2], [4, 6]], [[0], [3], [5], [1], [7], [2, 4, 6]], [[0, 3], [5], [1], [7], [2, 4, 6]], [[0, 3, 5], [1], [7], [2, 4, 6]], [[0], [3, 5], [1, 7], [2, 4, 6]], [[0, 3, 5], [1, 7], [2, 4, 6]]] :=
  of_decide_eq_true checkedBatch595.1

theorem checked596 : fastSearch 0 10 [0, 3, 1, 5, 7, 2, 6, 4] = out596 :=
  of_decide_eq_true checkedBatch595.2.1

theorem checked597 : fastSearch 0 10 [3, 0, 5, 1, 7, 2, 6, 4] = out597 :=
  of_decide_eq_true checkedBatch595.2.2.1

theorem next598 : fastNext 0 [0, 3, 1, 5, 2, 7, 4, 6] = [[[0], [3], [1, 5], [2, 7], [4], [6]], [[0], [3], [1, 5], [2], [7], [4, 6]], [[0], [3], [1], [5], [2, 7], [4, 6]], [[0, 3], [1, 5], [2, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch595.2.2.2.1

theorem next599 : fastNext 0 [0, 3, 1, 2, 5, 4, 7, 6] = [[[0], [3], [1, 2, 5], [4], [7], [6]], [[0, 3], [1, 2, 5], [4], [7], [6]], [[0], [3], [1, 2], [5], [4, 7], [6]], [[0], [3], [1], [2, 5], [4, 7], [6]]] :=
  of_decide_eq_true checkedBatch595.2.2.2.2

end MarkedDeterminantCoverage0
