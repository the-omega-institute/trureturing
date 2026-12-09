/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction29
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction29.checked580
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out580 : List Schedule := []

def out581 : List Schedule := []

def out582 : List Schedule := []

def out584 : List Schedule := []

private theorem checkedBatch580 :
    (decide (fastSearch 7 10 [4, 0, 2, 5, 7, 6, 3, 1] = out580) = true) ∧
    (decide (fastSearch 7 10 [0, 4, 5, 2, 7, 6, 3, 1] = out581) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 5, 2, 7, 6, 3, 1] = out582) = true) ∧
    (decide (fastNext 7 [0, 4, 2, 5, 1, 3, 6, 7] = [[[0, 4], [2, 5], [1], [3], [6], [7]],
      [[0, 4], [2], [5], [1, 3], [6], [7]],
      [[0], [4], [2, 5], [1, 3], [6], [7]],
      [[0, 4], [2], [5], [1], [3, 6], [7]],
      [[0], [4], [2, 5], [1], [3, 6], [7]],
      [[0], [4], [2], [5], [1, 3, 6], [7]],
      [[0, 4], [2, 5], [1, 3, 6], [7]],
      [[0, 4], [2, 5], [1, 3], [6, 7]],
      [[0, 4], [2, 5], [1], [3, 6, 7]],
      [[0, 4], [2], [5], [1, 3, 6, 7]],
      [[0], [4], [2, 5], [1, 3, 6, 7]],
      [[0, 4], [2, 5], [1, 3, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 2, 1, 6, 5, 3, 7] = out584) = true) := by decide +kernel

theorem checked580 : fastSearch 7 10 [4, 0, 2, 5, 7, 6, 3, 1] = out580 :=
  of_decide_eq_true checkedBatch580.1

theorem checked581 : fastSearch 7 10 [0, 4, 5, 2, 7, 6, 3, 1] = out581 :=
  of_decide_eq_true checkedBatch580.2.1

theorem checked582 : fastSearch 7 10 [4, 0, 5, 2, 7, 6, 3, 1] = out582 :=
  of_decide_eq_true checkedBatch580.2.2.1

theorem next583 : fastNext 7 [0, 4, 2, 5, 1, 3, 6, 7] = [[[0, 4], [2, 5], [1], [3], [6], [7]], [[0, 4], [2], [5], [1, 3], [6], [7]], [[0], [4], [2, 5], [1, 3], [6], [7]], [[0, 4], [2], [5], [1], [3, 6], [7]], [[0], [4], [2, 5], [1], [3, 6], [7]], [[0], [4], [2], [5], [1, 3, 6], [7]], [[0, 4], [2, 5], [1, 3, 6], [7]], [[0, 4], [2, 5], [1, 3], [6, 7]], [[0, 4], [2, 5], [1], [3, 6, 7]], [[0, 4], [2], [5], [1, 3, 6, 7]], [[0], [4], [2, 5], [1, 3, 6, 7]], [[0, 4], [2, 5], [1, 3, 6, 7]]] :=
  of_decide_eq_true checkedBatch580.2.2.2.1

theorem checked584 : fastSearch 7 10 [4, 0, 2, 1, 6, 5, 3, 7] = out584 :=
  of_decide_eq_true checkedBatch580.2.2.2.2

def out585 : List Schedule := []

def out586 : List Schedule := []

def out588 : List Schedule := []

def out589 : List Schedule := []

private theorem checkedBatch585 :
    (decide (fastSearch 7 10 [0, 4, 2, 6, 5, 1, 3, 7] = out585) = true) ∧
    (decide (fastSearch 7 10 [0, 4, 2, 6, 5, 1, 7, 3] = out586) = true) ∧
    (decide (fastNext 7 [0, 4, 2, 1, 5, 6, 3, 7] = [[[0, 4], [2], [1, 5], [6], [3], [7]],
      [[0, 4], [2], [1], [5, 6], [3], [7]],
      [[0], [4], [2], [1, 5, 6], [3], [7]],
      [[0], [4], [2], [1, 5, 6], [3, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 0, 5, 1, 6, 3, 7] = out588) = true) ∧
    (decide (fastSearch 7 10 [0, 5, 4, 2, 1, 6, 3, 7] = out589) = true) := by decide +kernel

theorem checked585 : fastSearch 7 10 [0, 4, 2, 6, 5, 1, 3, 7] = out585 :=
  of_decide_eq_true checkedBatch585.1

theorem checked586 : fastSearch 7 10 [0, 4, 2, 6, 5, 1, 7, 3] = out586 :=
  of_decide_eq_true checkedBatch585.2.1

theorem next587 : fastNext 7 [0, 4, 2, 1, 5, 6, 3, 7] = [[[0, 4], [2], [1, 5], [6], [3], [7]], [[0, 4], [2], [1], [5, 6], [3], [7]], [[0], [4], [2], [1, 5, 6], [3], [7]], [[0], [4], [2], [1, 5, 6], [3, 7]]] :=
  of_decide_eq_true checkedBatch585.2.2.1

theorem checked588 : fastSearch 7 10 [4, 2, 0, 5, 1, 6, 3, 7] = out588 :=
  of_decide_eq_true checkedBatch585.2.2.2.1

theorem checked589 : fastSearch 7 10 [0, 5, 4, 2, 1, 6, 3, 7] = out589 :=
  of_decide_eq_true checkedBatch585.2.2.2.2

def out590 : List Schedule := []

def out591 : List Schedule := []

def out592 : List Schedule := []

def out593 : List Schedule := []

def out594 : List Schedule := []

private theorem checkedBatch590 :
    (decide (fastSearch 7 9 [2, 5, 4, 0, 6, 1, 3, 7] = out590) = true) ∧
    (decide (fastSearch 7 9 [2, 4, 0, 6, 5, 1, 3, 7] = out591) = true) ∧
    (decide (fastSearch 7 9 [2, 0, 6, 5, 4, 1, 3, 7] = out592) = true) ∧
    (decide (fastSearch 7 9 [2, 4, 0, 5, 6, 3, 1, 7] = out593) = true) ∧
    (decide (fastSearch 7 9 [2, 0, 5, 4, 6, 3, 1, 7] = out594) = true) := by decide +kernel

theorem checked590 : fastSearch 7 9 [2, 5, 4, 0, 6, 1, 3, 7] = out590 :=
  of_decide_eq_true checkedBatch590.1

theorem checked591 : fastSearch 7 9 [2, 4, 0, 6, 5, 1, 3, 7] = out591 :=
  of_decide_eq_true checkedBatch590.2.1

theorem checked592 : fastSearch 7 9 [2, 0, 6, 5, 4, 1, 3, 7] = out592 :=
  of_decide_eq_true checkedBatch590.2.2.1

theorem checked593 : fastSearch 7 9 [2, 4, 0, 5, 6, 3, 1, 7] = out593 :=
  of_decide_eq_true checkedBatch590.2.2.2.1

theorem checked594 : fastSearch 7 9 [2, 0, 5, 4, 6, 3, 1, 7] = out594 :=
  of_decide_eq_true checkedBatch590.2.2.2.2

def out595 : List Schedule := []

def out596 : List Schedule := []

def out597 : List Schedule := []

def out598 : List Schedule := []

def out599 : List Schedule := []

private theorem checkedBatch595 :
    (decide (fastSearch 7 9 [2, 0, 4, 6, 5, 3, 1, 7] = out595) = true) ∧
    (decide (fastSearch 7 9 [2, 5, 4, 0, 6, 1, 7, 3] = out596) = true) ∧
    (decide (fastSearch 7 9 [2, 0, 6, 5, 4, 1, 7, 3] = out597) = true) ∧
    (decide (fastSearch 7 9 [2, 6, 5, 4, 0, 1, 7, 3] = out598) = true) ∧
    (decide (fastSearch 7 9 [2, 5, 4, 0, 6, 7, 3, 1] = out599) = true) := by decide +kernel

theorem checked595 : fastSearch 7 9 [2, 0, 4, 6, 5, 3, 1, 7] = out595 :=
  of_decide_eq_true checkedBatch595.1

theorem checked596 : fastSearch 7 9 [2, 5, 4, 0, 6, 1, 7, 3] = out596 :=
  of_decide_eq_true checkedBatch595.2.1

theorem checked597 : fastSearch 7 9 [2, 0, 6, 5, 4, 1, 7, 3] = out597 :=
  of_decide_eq_true checkedBatch595.2.2.1

theorem checked598 : fastSearch 7 9 [2, 6, 5, 4, 0, 1, 7, 3] = out598 :=
  of_decide_eq_true checkedBatch595.2.2.2.1

theorem checked599 : fastSearch 7 9 [2, 5, 4, 0, 6, 7, 3, 1] = out599 :=
  of_decide_eq_true checkedBatch595.2.2.2.2

end MarkedDeterminantCoverage7
