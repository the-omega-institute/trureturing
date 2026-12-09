/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction29
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction29.checked580
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out580 : List Schedule := []

def out581 : List Schedule := []

def out582 : List Schedule := []

def out584 : List Schedule := []

private theorem checkedBatch580 :
    (decide (fastSearch 2 10 [2, 3, 5, 1, 0, 7, 6, 4] = out580) = true) ∧
    (decide (fastSearch 2 10 [2, 3, 1, 5, 7, 0, 6, 4] = out581) = true) ∧
    (decide (fastSearch 2 10 [3, 2, 5, 1, 7, 0, 6, 4] = out582) = true) ∧
    (decide (fastNext 2 [2, 3, 1, 5, 0, 7, 4, 6] = [[[2], [3], [1, 5], [0, 7], [4], [6]],
      [[2], [3], [1, 5], [0], [7], [4, 6]],
      [[2], [3], [1], [5], [0, 7], [4, 6]],
      [[2, 3], [1, 5], [0, 7], [4, 6]]]) = true) ∧
    (decide (fastSearch 2 11 [2, 3, 1, 0, 7, 5, 4, 6] = out584) = true) := by decide +kernel

theorem checked580 : fastSearch 2 10 [2, 3, 5, 1, 0, 7, 6, 4] = out580 :=
  of_decide_eq_true checkedBatch580.1

theorem checked581 : fastSearch 2 10 [2, 3, 1, 5, 7, 0, 6, 4] = out581 :=
  of_decide_eq_true checkedBatch580.2.1

theorem checked582 : fastSearch 2 10 [3, 2, 5, 1, 7, 0, 6, 4] = out582 :=
  of_decide_eq_true checkedBatch580.2.2.1

theorem next583 : fastNext 2 [2, 3, 1, 5, 0, 7, 4, 6] = [[[2], [3], [1, 5], [0, 7], [4], [6]], [[2], [3], [1, 5], [0], [7], [4, 6]], [[2], [3], [1], [5], [0, 7], [4, 6]], [[2, 3], [1, 5], [0, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch580.2.2.2.1

theorem checked584 : fastSearch 2 11 [2, 3, 1, 0, 7, 5, 4, 6] = out584 :=
  of_decide_eq_true checkedBatch580.2.2.2.2

def out585 : List Schedule := []

def out586 : List Schedule := []

def out587 : List Schedule := []

def out588 : List Schedule := []

def out589 : List Schedule := []

private theorem checkedBatch585 :
    (decide (fastSearch 2 11 [2, 1, 3, 7, 5, 0, 4, 6] = out585) = true) ∧
    (decide (fastSearch 2 11 [2, 3, 1, 0, 5, 7, 6, 4] = out586) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 3, 5, 0, 7, 6, 4] = out587) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 3, 0, 7, 5, 6, 4] = out588) = true) ∧
    (decide (fastSearch 2 11 [2, 3, 1, 7, 5, 0, 6, 4] = out589) = true) := by decide +kernel

theorem checked585 : fastSearch 2 11 [2, 1, 3, 7, 5, 0, 4, 6] = out585 :=
  of_decide_eq_true checkedBatch585.1

theorem checked586 : fastSearch 2 11 [2, 3, 1, 0, 5, 7, 6, 4] = out586 :=
  of_decide_eq_true checkedBatch585.2.1

theorem checked587 : fastSearch 2 11 [2, 1, 3, 5, 0, 7, 6, 4] = out587 :=
  of_decide_eq_true checkedBatch585.2.2.1

theorem checked588 : fastSearch 2 11 [2, 1, 3, 0, 7, 5, 6, 4] = out588 :=
  of_decide_eq_true checkedBatch585.2.2.2.1

theorem checked589 : fastSearch 2 11 [2, 3, 1, 7, 5, 0, 6, 4] = out589 :=
  of_decide_eq_true checkedBatch585.2.2.2.2

def out592 : List Schedule := []

def out593 : List Schedule := []

def out594 : List Schedule := []

private theorem checkedBatch590 :
    (decide (fastNext 2 [2, 1, 3, 0, 5, 7, 4, 6] = [[[2], [1, 3], [0, 5], [7], [4], [6]],
      [[2], [1, 3], [0], [5, 7], [4], [6]],
      [[2], [1], [3], [0, 5, 7], [4], [6]],
      [[2], [1, 3], [0], [5], [7], [4, 6]],
      [[2], [1], [3], [0, 5], [7], [4, 6]],
      [[2], [1], [3], [0], [5, 7], [4, 6]],
      [[2], [1, 3], [0, 5, 7], [4, 6]]]) = true) ∧
    (decide (fastNext 2 [2, 1, 0, 3, 5, 4, 7, 6] = [[[2], [1], [0, 3, 5], [4], [7], [6]],
      [[2], [1], [0, 3], [5], [4, 7], [6]],
      [[2], [1], [0], [3, 5], [4, 7], [6]]]) = true) ∧
    (decide (fastSearch 2 11 [1, 3, 5, 2, 0, 7, 4, 6] = out592) = true) ∧
    (decide (fastSearch 2 11 [3, 1, 0, 2, 7, 5, 4, 6] = out593) = true) ∧
    (decide (fastSearch 2 11 [3, 1, 7, 5, 2, 0, 4, 6] = out594) = true) := by decide +kernel

theorem next590 : fastNext 2 [2, 1, 3, 0, 5, 7, 4, 6] = [[[2], [1, 3], [0, 5], [7], [4], [6]], [[2], [1, 3], [0], [5, 7], [4], [6]], [[2], [1], [3], [0, 5, 7], [4], [6]], [[2], [1, 3], [0], [5], [7], [4, 6]], [[2], [1], [3], [0, 5], [7], [4, 6]], [[2], [1], [3], [0], [5, 7], [4, 6]], [[2], [1, 3], [0, 5, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch590.1

theorem next591 : fastNext 2 [2, 1, 0, 3, 5, 4, 7, 6] = [[[2], [1], [0, 3, 5], [4], [7], [6]], [[2], [1], [0, 3], [5], [4, 7], [6]], [[2], [1], [0], [3, 5], [4, 7], [6]]] :=
  of_decide_eq_true checkedBatch590.2.1

theorem checked592 : fastSearch 2 11 [1, 3, 5, 2, 0, 7, 4, 6] = out592 :=
  of_decide_eq_true checkedBatch590.2.2.1

theorem checked593 : fastSearch 2 11 [3, 1, 0, 2, 7, 5, 4, 6] = out593 :=
  of_decide_eq_true checkedBatch590.2.2.2.1

theorem checked594 : fastSearch 2 11 [3, 1, 7, 5, 2, 0, 4, 6] = out594 :=
  of_decide_eq_true checkedBatch590.2.2.2.2

def out595 : List Schedule := []

def out596 : List Schedule := []

def out597 : List Schedule := []

def out598 : List Schedule := []

def out599 : List Schedule := []

private theorem checkedBatch595 :
    (decide (fastSearch 2 11 [3, 1, 0, 2, 5, 7, 6, 4] = out595) = true) ∧
    (decide (fastSearch 2 11 [3, 1, 5, 2, 0, 7, 6, 4] = out596) = true) ∧
    (decide (fastSearch 2 11 [1, 3, 0, 2, 7, 5, 6, 4] = out597) = true) ∧
    (decide (fastSearch 2 11 [3, 1, 2, 0, 7, 5, 6, 4] = out598) = true) ∧
    (decide (fastSearch 2 11 [3, 1, 0, 7, 5, 2, 6, 4] = out599) = true) := by decide +kernel

theorem checked595 : fastSearch 2 11 [3, 1, 0, 2, 5, 7, 6, 4] = out595 :=
  of_decide_eq_true checkedBatch595.1

theorem checked596 : fastSearch 2 11 [3, 1, 5, 2, 0, 7, 6, 4] = out596 :=
  of_decide_eq_true checkedBatch595.2.1

theorem checked597 : fastSearch 2 11 [1, 3, 0, 2, 7, 5, 6, 4] = out597 :=
  of_decide_eq_true checkedBatch595.2.2.1

theorem checked598 : fastSearch 2 11 [3, 1, 2, 0, 7, 5, 6, 4] = out598 :=
  of_decide_eq_true checkedBatch595.2.2.2.1

theorem checked599 : fastSearch 2 11 [3, 1, 0, 7, 5, 2, 6, 4] = out599 :=
  of_decide_eq_true checkedBatch595.2.2.2.2

end MarkedDeterminantCoverage2
