/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction29
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction29.checked580
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out580 : List Schedule := []

def out581 : List Schedule := []

def out583 : List Schedule := []

def out584 : List Schedule := []

private theorem checkedBatch580 :
    (decide (fastSearch 4 10 [2, 3, 7, 6, 4, 1, 0, 5] = out580) = true) ∧
    (decide (fastSearch 4 10 [3, 2, 7, 6, 4, 1, 0, 5] = out581) = true) ∧
    (decide (fastNext 4 [2, 3, 0, 1, 4, 6, 7, 5] = [[[2, 3], [0, 1], [4], [6], [7], [5]],
      [[2], [3], [0], [1, 4, 6], [7], [5]],
      [[2, 3], [0, 1, 4, 6], [7], [5]],
      [[2, 3], [0], [1], [4], [6, 7], [5]],
      [[2], [3], [0, 1], [4], [6, 7], [5]],
      [[2, 3], [0, 1, 4], [6, 7], [5]],
      [[2, 3], [0, 1], [4, 6, 7], [5]],
      [[2, 3], [0], [1, 4, 6, 7], [5]],
      [[2], [3], [0, 1, 4, 6, 7], [5]],
      [[2, 3], [0, 1, 4, 6, 7], [5]]]) = true) ∧
    (decide (fastSearch 4 10 [3, 2, 6, 0, 4, 1, 7, 5] = out583) = true) ∧
    (decide (fastSearch 4 10 [3, 2, 0, 6, 4, 7, 1, 5] = out584) = true) := by decide +kernel

theorem checked580 : fastSearch 4 10 [2, 3, 7, 6, 4, 1, 0, 5] = out580 :=
  of_decide_eq_true checkedBatch580.1

theorem checked581 : fastSearch 4 10 [3, 2, 7, 6, 4, 1, 0, 5] = out581 :=
  of_decide_eq_true checkedBatch580.2.1

theorem next582 : fastNext 4 [2, 3, 0, 1, 4, 6, 7, 5] = [[[2, 3], [0, 1], [4], [6], [7], [5]], [[2], [3], [0], [1, 4, 6], [7], [5]], [[2, 3], [0, 1, 4, 6], [7], [5]], [[2, 3], [0], [1], [4], [6, 7], [5]], [[2], [3], [0, 1], [4], [6, 7], [5]], [[2, 3], [0, 1, 4], [6, 7], [5]], [[2, 3], [0, 1], [4, 6, 7], [5]], [[2, 3], [0], [1, 4, 6, 7], [5]], [[2], [3], [0, 1, 4, 6, 7], [5]], [[2, 3], [0, 1, 4, 6, 7], [5]]] :=
  of_decide_eq_true checkedBatch580.2.2.1

theorem checked583 : fastSearch 4 10 [3, 2, 6, 0, 4, 1, 7, 5] = out583 :=
  of_decide_eq_true checkedBatch580.2.2.2.1

theorem checked584 : fastSearch 4 10 [3, 2, 0, 6, 4, 7, 1, 5] = out584 :=
  of_decide_eq_true checkedBatch580.2.2.2.2

def out585 : List Schedule := []

def out586 : List Schedule := []

def out587 : List Schedule := []

def out588 : List Schedule := [[[[2], [3, 6, 7], [4], [0], [1], [5]], [[2, 7], [6], [3], [4], [0], [1, 5]], [[7], [2, 6], [3], [4], [0, 5], [1]], [[7], [6], [2, 3, 4, 5], [0, 1]]], [[[2], [3, 6], [7], [4], [0], [1, 5]], [[2, 6], [3, 7], [4], [0], [5], [1]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]], [[[2], [3, 6], [7], [4], [0], [1, 5]], [[2], [6], [3, 7], [4], [0, 5], [1]], [[2, 6, 7], [3], [4], [5], [0], [1]], [[7], [6], [2, 3, 4, 5], [0, 1]]]]

def out589 : List Schedule := []

private theorem checkedBatch585 :
    (decide (fastSearch 4 9 [6, 3, 2, 0, 4, 7, 1, 5] = out585) = true) ∧
    (decide (fastSearch 4 9 [6, 3, 2, 4, 0, 7, 1, 5] = out586) = true) ∧
    (decide (fastSearch 4 9 [6, 3, 2, 0, 7, 4, 1, 5] = out587) = true) ∧
    (decide (fastSearch 4 9 [2, 3, 6, 7, 4, 0, 1, 5] = out588) = true) ∧
    (decide (fastSearch 4 9 [6, 3, 2, 7, 4, 0, 1, 5] = out589) = true) := by decide +kernel

theorem checked585 : fastSearch 4 9 [6, 3, 2, 0, 4, 7, 1, 5] = out585 :=
  of_decide_eq_true checkedBatch585.1

theorem checked586 : fastSearch 4 9 [6, 3, 2, 4, 0, 7, 1, 5] = out586 :=
  of_decide_eq_true checkedBatch585.2.1

theorem checked587 : fastSearch 4 9 [6, 3, 2, 0, 7, 4, 1, 5] = out587 :=
  of_decide_eq_true checkedBatch585.2.2.1

theorem checked588 : fastSearch 4 9 [2, 3, 6, 7, 4, 0, 1, 5] = out588 :=
  of_decide_eq_true checkedBatch585.2.2.2.1

theorem checked589 : fastSearch 4 9 [6, 3, 2, 7, 4, 0, 1, 5] = out589 :=
  of_decide_eq_true checkedBatch585.2.2.2.2

def out590 : List Schedule := []

def out591 : List Schedule := [[[[2], [6], [3], [0, 4, 7], [5], [1]], [[2, 6], [3, 7], [4], [0], [5], [1]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]], [[[2], [6], [3], [0, 4, 7], [5], [1]], [[2], [6], [3, 7], [4], [0, 5], [1]], [[2, 6, 7], [3], [4], [5], [0], [1]], [[7], [6], [2, 3, 4, 5], [0, 1]]]]

def out592 : List Schedule := []

def out593 : List Schedule := [[[[2, 6], [3, 7], [4], [0], [5], [1]], [[6], [2, 7], [3], [4], [0, 5], [1]], [[6, 7], [2, 3, 4, 5], [0, 1]]], [[[2], [6], [3, 7], [4], [0, 5], [1]], [[2, 6, 7], [3], [4], [5], [0], [1]], [[7], [6], [2, 3, 4, 5], [0, 1]]]]

def out594 : List Schedule := []

private theorem checkedBatch590 :
    (decide (fastSearch 4 9 [3, 2, 6, 0, 4, 7, 5, 1] = out590) = true) ∧
    (decide (fastSearch 4 9 [2, 6, 3, 0, 4, 7, 5, 1] = out591) = true) ∧
    (decide (fastSearch 4 9 [3, 2, 6, 7, 4, 0, 5, 1] = out592) = true) ∧
    (decide (fastSearch 4 9 [2, 6, 3, 7, 4, 0, 5, 1] = out593) = true) ∧
    (decide (fastSearch 4 9 [6, 3, 2, 7, 4, 0, 5, 1] = out594) = true) := by decide +kernel

theorem checked590 : fastSearch 4 9 [3, 2, 6, 0, 4, 7, 5, 1] = out590 :=
  of_decide_eq_true checkedBatch590.1

theorem checked591 : fastSearch 4 9 [2, 6, 3, 0, 4, 7, 5, 1] = out591 :=
  of_decide_eq_true checkedBatch590.2.1

theorem checked592 : fastSearch 4 9 [3, 2, 6, 7, 4, 0, 5, 1] = out592 :=
  of_decide_eq_true checkedBatch590.2.2.1

theorem checked593 : fastSearch 4 9 [2, 6, 3, 7, 4, 0, 5, 1] = out593 :=
  of_decide_eq_true checkedBatch590.2.2.2.1

theorem checked594 : fastSearch 4 9 [6, 3, 2, 7, 4, 0, 5, 1] = out594 :=
  of_decide_eq_true checkedBatch590.2.2.2.2

def out598 : List Schedule := [[[[2], [6], [0], [1, 4, 5], [3], [7]], [[2, 6], [0], [5], [4], [1], [3, 7]], [[6], [2], [0, 5], [4], [1, 7], [3]], [[6], [2], [5], [0, 4, 7], [1], [3]], [[6], [2, 5, 7], [4], [0], [1], [3]], [[6], [7], [5], [2, 4], [0, 1, 3]], [[6, 7], [5], [4], [2, 3], [1], [0]]], [[[2], [6], [0], [1, 4, 5], [3], [7]], [[2], [6], [0, 5], [4], [1], [3, 7]], [[2, 6], [5], [0], [4], [1, 7], [3]], [[6], [2], [5], [0, 4, 7], [1], [3]], [[6], [2, 5, 7], [4], [0], [1], [3]], [[6], [7], [5], [2, 4], [0, 1, 3]], [[6, 7], [5], [4], [2, 3], [1], [0]]], [[[2, 6], [0, 1, 4, 5], [3], [7]], [[6], [2], [5], [4], [1], [0, 3, 7]], [[6], [2, 5], [4], [1, 7], [3], [0]], [[6], [5], [2, 4, 7], [1], [3], [0]], [[6], [5, 7], [4], [2], [1, 3], [0]], [[6, 7], [5], [4], [2, 3], [1], [0]]], [[[2, 6], [0], [1], [4], [5], [3, 7]], [[6], [2], [0], [1, 4, 5], [7], [3]], [[6], [2], [0, 5], [4], [1, 7], [3]], [[6], [2], [5], [0, 4, 7], [1], [3]], [[6], [2, 5, 7], [4], [0], [1], [3]], [[6], [7], [5], [2, 4], [0, 1, 3]], [[6, 7], [5], [4], [2, 3], [1], [0]]], [[[2, 6], [0], [1, 4, 5], [3, 7]], [[6], [2], [0, 5], [4], [1, 7], [3]], [[6], [2], [5], [0, 4, 7], [1], [3]], [[6], [2, 5, 7], [4], [0], [1], [3]], [[6], [7], [5], [2, 4], [0, 1, 3]], [[6, 7], [5], [4], [2, 3], [1], [0]]], [[[2, 6], [0, 1, 4, 5], [3, 7]], [[6], [2, 5], [4], [1], [0, 7], [3]], [[6], [5], [2], [4], [1, 7], [0, 3]], [[6], [5], [2, 4, 7], [1], [3], [0]], [[6], [5, 7], [4], [2], [1, 3], [0]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

def out599 : List Schedule := []

private theorem checkedBatch595 :
    (decide (fastNext 4 [2, 3, 6, 0, 4, 7, 1, 5] = [[[2, 3, 6], [0], [4], [7], [1], [5]],
      [[2, 3, 6], [0, 4], [7], [1], [5]],
      [[2, 3, 6], [0], [4, 7], [1], [5]],
      [[2], [3], [6], [0, 4, 7], [1], [5]],
      [[2, 3, 6], [0, 4, 7], [1], [5]],
      [[2, 3], [6], [0], [4], [7], [1, 5]],
      [[2], [3, 6], [0], [4], [7], [1, 5]],
      [[2, 3], [6], [0, 4, 7], [1, 5]],
      [[2], [3, 6], [0, 4, 7], [1, 5]],
      [[2, 3, 6], [0, 4, 7], [1, 5]]]) = true) ∧
    (decide (fastNext 4 [2, 3, 0, 6, 4, 1, 7, 5] = [[[2, 3], [0, 6], [4], [1], [7], [5]],
      [[2, 3], [0], [6], [4], [1, 7], [5]],
      [[2], [3], [0, 6], [4], [1, 7], [5]]]) = true) ∧
    (decide (fastNext 4 [2, 0, 3, 1, 4, 6, 5, 7] = [[[2], [0], [3], [1, 4, 6], [5], [7]],
      [[2], [0, 3], [1], [4], [6], [5, 7]],
      [[2], [0, 3], [1, 4, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 4 10 [2, 6, 0, 1, 4, 5, 3, 7] = out598) = true) ∧
    (decide (fastSearch 4 10 [2, 6, 0, 1, 4, 3, 7, 5] = out599) = true) := by decide +kernel

theorem next595 : fastNext 4 [2, 3, 6, 0, 4, 7, 1, 5] = [[[2, 3, 6], [0], [4], [7], [1], [5]], [[2, 3, 6], [0, 4], [7], [1], [5]], [[2, 3, 6], [0], [4, 7], [1], [5]], [[2], [3], [6], [0, 4, 7], [1], [5]], [[2, 3, 6], [0, 4, 7], [1], [5]], [[2, 3], [6], [0], [4], [7], [1, 5]], [[2], [3, 6], [0], [4], [7], [1, 5]], [[2, 3], [6], [0, 4, 7], [1, 5]], [[2], [3, 6], [0, 4, 7], [1, 5]], [[2, 3, 6], [0, 4, 7], [1, 5]]] :=
  of_decide_eq_true checkedBatch595.1

theorem next596 : fastNext 4 [2, 3, 0, 6, 4, 1, 7, 5] = [[[2, 3], [0, 6], [4], [1], [7], [5]], [[2, 3], [0], [6], [4], [1, 7], [5]], [[2], [3], [0, 6], [4], [1, 7], [5]]] :=
  of_decide_eq_true checkedBatch595.2.1

theorem next597 : fastNext 4 [2, 0, 3, 1, 4, 6, 5, 7] = [[[2], [0], [3], [1, 4, 6], [5], [7]], [[2], [0, 3], [1], [4], [6], [5, 7]], [[2], [0, 3], [1, 4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch595.2.2.1

theorem checked598 : fastSearch 4 10 [2, 6, 0, 1, 4, 5, 3, 7] = out598 :=
  of_decide_eq_true checkedBatch595.2.2.2.1

theorem checked599 : fastSearch 4 10 [2, 6, 0, 1, 4, 3, 7, 5] = out599 :=
  of_decide_eq_true checkedBatch595.2.2.2.2

end MarkedDeterminantCoverage4
