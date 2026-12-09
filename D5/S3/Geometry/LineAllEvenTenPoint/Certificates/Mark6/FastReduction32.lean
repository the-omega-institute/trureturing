/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction32
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction32.checked640
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out640 : List Schedule := []

def out641 : List Schedule := []

def out642 : List Schedule := []

def out644 : List Schedule := []

private theorem checkedBatch640 :
    (decide (fastSearch 6 10 [1, 5, 3, 0, 4, 7, 2, 6] = out640) = true) ∧
    (decide (fastSearch 6 10 [1, 3, 5, 4, 0, 7, 2, 6] = out641) = true) ∧
    (decide (fastSearch 6 10 [5, 3, 1, 4, 0, 7, 2, 6] = out642) = true) ∧
    (decide (fastNext 6 [1, 3, 5, 0, 4, 2, 7, 6] = [[[1, 3, 5], [0], [4], [2], [7], [6]],
      [[1, 3], [5], [0, 4], [2], [7], [6]],
      [[1], [3, 5], [0, 4], [2], [7], [6]],
      [[1, 3], [5], [0], [4], [2, 7], [6]],
      [[1], [3, 5], [0], [4], [2, 7], [6]],
      [[1], [3], [5], [0, 4], [2, 7], [6]],
      [[1, 3, 5], [0, 4], [2, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 10 [5, 3, 1, 0, 2, 7, 4, 6] = out644) = true) := by decide +kernel

theorem checked640 : fastSearch 6 10 [1, 5, 3, 0, 4, 7, 2, 6] = out640 :=
  of_decide_eq_true checkedBatch640.1

theorem checked641 : fastSearch 6 10 [1, 3, 5, 4, 0, 7, 2, 6] = out641 :=
  of_decide_eq_true checkedBatch640.2.1

theorem checked642 : fastSearch 6 10 [5, 3, 1, 4, 0, 7, 2, 6] = out642 :=
  of_decide_eq_true checkedBatch640.2.2.1

theorem next643 : fastNext 6 [1, 3, 5, 0, 4, 2, 7, 6] = [[[1, 3, 5], [0], [4], [2], [7], [6]], [[1, 3], [5], [0, 4], [2], [7], [6]], [[1], [3, 5], [0, 4], [2], [7], [6]], [[1, 3], [5], [0], [4], [2, 7], [6]], [[1], [3, 5], [0], [4], [2, 7], [6]], [[1], [3], [5], [0, 4], [2, 7], [6]], [[1, 3, 5], [0, 4], [2, 7], [6]]] :=
  of_decide_eq_true checkedBatch640.2.2.2.1

theorem checked644 : fastSearch 6 10 [5, 3, 1, 0, 2, 7, 4, 6] = out644 :=
  of_decide_eq_true checkedBatch640.2.2.2.2

def out645 : List Schedule := []

def out646 : List Schedule := []

def out647 : List Schedule := []

def out648 : List Schedule := []

def out649 : List Schedule := []

private theorem checkedBatch645 :
    (decide (fastSearch 6 10 [3, 1, 5, 0, 7, 2, 4, 6] = out645) = true) ∧
    (decide (fastSearch 6 10 [1, 3, 5, 7, 2, 0, 4, 6] = out646) = true) ∧
    (decide (fastSearch 6 10 [5, 3, 1, 7, 2, 0, 4, 6] = out647) = true) ∧
    (decide (fastSearch 6 10 [5, 3, 1, 0, 2, 7, 6, 4] = out648) = true) ∧
    (decide (fastSearch 6 10 [1, 3, 5, 7, 2, 0, 6, 4] = out649) = true) := by decide +kernel

theorem checked645 : fastSearch 6 10 [3, 1, 5, 0, 7, 2, 4, 6] = out645 :=
  of_decide_eq_true checkedBatch645.1

theorem checked646 : fastSearch 6 10 [1, 3, 5, 7, 2, 0, 4, 6] = out646 :=
  of_decide_eq_true checkedBatch645.2.1

theorem checked647 : fastSearch 6 10 [5, 3, 1, 7, 2, 0, 4, 6] = out647 :=
  of_decide_eq_true checkedBatch645.2.2.1

theorem checked648 : fastSearch 6 10 [5, 3, 1, 0, 2, 7, 6, 4] = out648 :=
  of_decide_eq_true checkedBatch645.2.2.2.1

theorem checked649 : fastSearch 6 10 [1, 3, 5, 7, 2, 0, 6, 4] = out649 :=
  of_decide_eq_true checkedBatch645.2.2.2.2

def out650 : List Schedule := []

def out652 : List Schedule := []

def out653 : List Schedule := []

private theorem checkedBatch650 :
    (decide (fastSearch 6 10 [5, 3, 1, 7, 2, 0, 6, 4] = out650) = true) ∧
    (decide (fastNext 6 [1, 3, 5, 0, 2, 7, 4, 6] = [[[1, 3, 5], [0], [2], [7], [4], [6]],
      [[1, 3], [5], [0, 2], [7], [4], [6]],
      [[1], [3, 5], [0, 2], [7], [4], [6]],
      [[1, 3], [5], [0], [2, 7], [4], [6]],
      [[1], [3, 5], [0], [2, 7], [4], [6]],
      [[1], [3], [5], [0, 2, 7], [4], [6]],
      [[1, 3, 5], [0, 2, 7], [4], [6]],
      [[1, 3, 5], [0], [2], [7], [4, 6]],
      [[1], [3], [5], [0, 2, 7], [4, 6]],
      [[1, 3, 5], [0, 2, 7], [4, 6]]]) = true) ∧
    (decide (fastSearch 6 11 [1, 3, 0, 5, 7, 4, 2, 6] = out652) = true) ∧
    (decide (fastSearch 6 11 [3, 1, 5, 0, 7, 4, 2, 6] = out653) = true) ∧
    (decide (fastNext 6 [1, 3, 0, 5, 2, 4, 7, 6] = [[[1, 3], [0, 5], [2], [4], [7], [6]],
      [[1, 3], [0], [5], [2, 4], [7], [6]],
      [[1], [3], [0, 5], [2, 4], [7], [6]],
      [[1, 3], [0], [5], [2], [4, 7], [6]],
      [[1], [3], [0, 5], [2], [4, 7], [6]],
      [[1], [3], [0], [5], [2, 4, 7], [6]],
      [[1, 3], [0, 5], [2, 4, 7], [6]]]) = true) := by decide +kernel

theorem checked650 : fastSearch 6 10 [5, 3, 1, 7, 2, 0, 6, 4] = out650 :=
  of_decide_eq_true checkedBatch650.1

theorem next651 : fastNext 6 [1, 3, 5, 0, 2, 7, 4, 6] = [[[1, 3, 5], [0], [2], [7], [4], [6]], [[1, 3], [5], [0, 2], [7], [4], [6]], [[1], [3, 5], [0, 2], [7], [4], [6]], [[1, 3], [5], [0], [2, 7], [4], [6]], [[1], [3, 5], [0], [2, 7], [4], [6]], [[1], [3], [5], [0, 2, 7], [4], [6]], [[1, 3, 5], [0, 2, 7], [4], [6]], [[1, 3, 5], [0], [2], [7], [4, 6]], [[1], [3], [5], [0, 2, 7], [4, 6]], [[1, 3, 5], [0, 2, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch650.2.1

theorem checked652 : fastSearch 6 11 [1, 3, 0, 5, 7, 4, 2, 6] = out652 :=
  of_decide_eq_true checkedBatch650.2.2.1

theorem checked653 : fastSearch 6 11 [3, 1, 5, 0, 7, 4, 2, 6] = out653 :=
  of_decide_eq_true checkedBatch650.2.2.2.1

theorem next654 : fastNext 6 [1, 3, 0, 5, 2, 4, 7, 6] = [[[1, 3], [0, 5], [2], [4], [7], [6]], [[1, 3], [0], [5], [2, 4], [7], [6]], [[1], [3], [0, 5], [2, 4], [7], [6]], [[1, 3], [0], [5], [2], [4, 7], [6]], [[1], [3], [0, 5], [2], [4, 7], [6]], [[1], [3], [0], [5], [2, 4, 7], [6]], [[1, 3], [0, 5], [2, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch650.2.2.2.2

def out655 : List Schedule := []

def out656 : List Schedule := []

def out657 : List Schedule := []

def out658 : List Schedule := []

def out659 : List Schedule := []

private theorem checkedBatch655 :
    (decide (fastSearch 6 11 [1, 3, 5, 2, 0, 7, 4, 6] = out655) = true) ∧
    (decide (fastSearch 6 11 [3, 1, 0, 2, 7, 5, 4, 6] = out656) = true) ∧
    (decide (fastSearch 6 11 [1, 3, 2, 0, 7, 5, 4, 6] = out657) = true) ∧
    (decide (fastSearch 6 11 [1, 3, 0, 7, 5, 2, 4, 6] = out658) = true) ∧
    (decide (fastSearch 6 11 [3, 1, 2, 0, 7, 5, 6, 4] = out659) = true) := by decide +kernel

theorem checked655 : fastSearch 6 11 [1, 3, 5, 2, 0, 7, 4, 6] = out655 :=
  of_decide_eq_true checkedBatch655.1

theorem checked656 : fastSearch 6 11 [3, 1, 0, 2, 7, 5, 4, 6] = out656 :=
  of_decide_eq_true checkedBatch655.2.1

theorem checked657 : fastSearch 6 11 [1, 3, 2, 0, 7, 5, 4, 6] = out657 :=
  of_decide_eq_true checkedBatch655.2.2.1

theorem checked658 : fastSearch 6 11 [1, 3, 0, 7, 5, 2, 4, 6] = out658 :=
  of_decide_eq_true checkedBatch655.2.2.2.1

theorem checked659 : fastSearch 6 11 [3, 1, 2, 0, 7, 5, 6, 4] = out659 :=
  of_decide_eq_true checkedBatch655.2.2.2.2

end MarkedDeterminantCoverage6
