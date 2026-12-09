/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction32
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction32.next640
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out641 : List Schedule := []

def out642 : List Schedule := []

def out643 : List Schedule := []

private theorem checkedBatch640 :
    (decide (fastNext 5 [0, 2, 1, 4, 3, 7, 6, 5] = [[[0, 2], [1, 4], [3], [7], [6], [5]],
      [[0, 2], [1], [4], [3, 7], [6], [5]],
      [[0], [2], [1, 4], [3, 7], [6], [5]]]) = true) ∧
    (decide (fastSearch 5 11 [2, 4, 1, 7, 0, 3, 6, 5] = out641) = true) ∧
    (decide (fastSearch 5 11 [2, 4, 1, 0, 7, 6, 3, 5] = out642) = true) ∧
    (decide (fastSearch 5 11 [2, 1, 4, 7, 0, 6, 3, 5] = out643) = true) ∧
    (decide (fastNext 5 [2, 1, 4, 0, 7, 3, 6, 5] = [[[2], [1, 4], [0, 7], [3], [6], [5]],
      [[2], [1, 4], [0], [7], [3, 6], [5]],
      [[2], [1], [4], [0, 7], [3, 6], [5]]]) = true) := by decide +kernel

theorem next640 : fastNext 5 [0, 2, 1, 4, 3, 7, 6, 5] = [[[0, 2], [1, 4], [3], [7], [6], [5]], [[0, 2], [1], [4], [3, 7], [6], [5]], [[0], [2], [1, 4], [3, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch640.1

theorem checked641 : fastSearch 5 11 [2, 4, 1, 7, 0, 3, 6, 5] = out641 :=
  of_decide_eq_true checkedBatch640.2.1

theorem checked642 : fastSearch 5 11 [2, 4, 1, 0, 7, 6, 3, 5] = out642 :=
  of_decide_eq_true checkedBatch640.2.2.1

theorem checked643 : fastSearch 5 11 [2, 1, 4, 7, 0, 6, 3, 5] = out643 :=
  of_decide_eq_true checkedBatch640.2.2.2.1

theorem next644 : fastNext 5 [2, 1, 4, 0, 7, 3, 6, 5] = [[[2], [1, 4], [0, 7], [3], [6], [5]], [[2], [1, 4], [0], [7], [3, 6], [5]], [[2], [1], [4], [0, 7], [3, 6], [5]]] :=
  of_decide_eq_true checkedBatch640.2.2.2.2

def out646 : List Schedule := []

def out647 : List Schedule := []

def out648 : List Schedule := []

private theorem checkedBatch645 :
    (decide (fastNext 5 [2, 1, 0, 4, 3, 7, 6, 5] = [[[2], [1], [0, 4], [3, 7], [6], [5]]]) = true) ∧
    (decide (fastSearch 5 11 [1, 4, 0, 7, 3, 2, 6, 5] = out646) = true) ∧
    (decide (fastSearch 5 11 [1, 4, 0, 3, 7, 6, 2, 5] = out647) = true) ∧
    (decide (fastSearch 5 11 [1, 0, 4, 7, 3, 6, 2, 5] = out648) = true) ∧
    (decide (fastNext 5 [1, 0, 4, 3, 7, 2, 6, 5] = [[[1], [0, 4], [3, 7], [2], [6], [5]],
      [[1], [0, 4], [3], [7], [2, 6], [5]],
      [[1], [0], [4], [3, 7], [2, 6], [5]]]) = true) := by decide +kernel

theorem next645 : fastNext 5 [2, 1, 0, 4, 3, 7, 6, 5] = [[[2], [1], [0, 4], [3, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch645.1

theorem checked646 : fastSearch 5 11 [1, 4, 0, 7, 3, 2, 6, 5] = out646 :=
  of_decide_eq_true checkedBatch645.2.1

theorem checked647 : fastSearch 5 11 [1, 4, 0, 3, 7, 6, 2, 5] = out647 :=
  of_decide_eq_true checkedBatch645.2.2.1

theorem checked648 : fastSearch 5 11 [1, 0, 4, 7, 3, 6, 2, 5] = out648 :=
  of_decide_eq_true checkedBatch645.2.2.2.1

theorem next649 : fastNext 5 [1, 0, 4, 3, 7, 2, 6, 5] = [[[1], [0, 4], [3, 7], [2], [6], [5]], [[1], [0, 4], [3], [7], [2, 6], [5]], [[1], [0], [4], [3, 7], [2, 6], [5]]] :=
  of_decide_eq_true checkedBatch645.2.2.2.2

def out650 : List Schedule := []

def out651 : List Schedule := []

def out652 : List Schedule := []

def out653 : List Schedule := []

def out654 : List Schedule := []

private theorem checkedBatch650 :
    (decide (fastSearch 5 11 [4, 0, 3, 1, 7, 2, 6, 5] = out650) = true) ∧
    (decide (fastSearch 5 11 [4, 0, 1, 7, 3, 2, 6, 5] = out651) = true) ∧
    (decide (fastSearch 5 11 [0, 4, 7, 3, 1, 2, 6, 5] = out652) = true) ∧
    (decide (fastSearch 5 11 [4, 0, 1, 3, 7, 6, 2, 5] = out653) = true) ∧
    (decide (fastSearch 5 11 [0, 4, 3, 1, 7, 6, 2, 5] = out654) = true) := by decide +kernel

theorem checked650 : fastSearch 5 11 [4, 0, 3, 1, 7, 2, 6, 5] = out650 :=
  of_decide_eq_true checkedBatch650.1

theorem checked651 : fastSearch 5 11 [4, 0, 1, 7, 3, 2, 6, 5] = out651 :=
  of_decide_eq_true checkedBatch650.2.1

theorem checked652 : fastSearch 5 11 [0, 4, 7, 3, 1, 2, 6, 5] = out652 :=
  of_decide_eq_true checkedBatch650.2.2.1

theorem checked653 : fastSearch 5 11 [4, 0, 1, 3, 7, 6, 2, 5] = out653 :=
  of_decide_eq_true checkedBatch650.2.2.2.1

theorem checked654 : fastSearch 5 11 [0, 4, 3, 1, 7, 6, 2, 5] = out654 :=
  of_decide_eq_true checkedBatch650.2.2.2.2

def out655 : List Schedule := []

def out656 : List Schedule := []

def out659 : List Schedule := []

private theorem checkedBatch655 :
    (decide (fastSearch 5 11 [0, 4, 1, 7, 3, 6, 2, 5] = out655) = true) ∧
    (decide (fastSearch 5 11 [4, 0, 7, 3, 1, 6, 2, 5] = out656) = true) ∧
    (decide (fastNext 5 [0, 4, 1, 3, 7, 2, 6, 5] = [[[0, 4], [1, 3], [7], [2], [6], [5]],
      [[0, 4], [1], [3, 7], [2], [6], [5]],
      [[0], [4], [1, 3, 7], [2], [6], [5]],
      [[0, 4], [1], [3], [7], [2, 6], [5]],
      [[0], [4], [1, 3], [7], [2, 6], [5]],
      [[0], [4], [1], [3, 7], [2, 6], [5]],
      [[0, 4], [1, 3, 7], [2, 6], [5]]]) = true) ∧
    (decide (fastNext 5 [0, 1, 4, 3, 2, 7, 6, 5] = [[[0, 1, 4], [3], [2], [7], [6], [5]],
      [[0, 1], [4], [3], [2, 7], [6], [5]],
      [[0], [1, 4], [3], [2, 7], [6], [5]]]) = true) ∧
    (decide (fastSearch 5 11 [4, 1, 3, 0, 7, 2, 6, 5] = out659) = true) := by decide +kernel

theorem checked655 : fastSearch 5 11 [0, 4, 1, 7, 3, 6, 2, 5] = out655 :=
  of_decide_eq_true checkedBatch655.1

theorem checked656 : fastSearch 5 11 [4, 0, 7, 3, 1, 6, 2, 5] = out656 :=
  of_decide_eq_true checkedBatch655.2.1

theorem next657 : fastNext 5 [0, 4, 1, 3, 7, 2, 6, 5] = [[[0, 4], [1, 3], [7], [2], [6], [5]], [[0, 4], [1], [3, 7], [2], [6], [5]], [[0], [4], [1, 3, 7], [2], [6], [5]], [[0, 4], [1], [3], [7], [2, 6], [5]], [[0], [4], [1, 3], [7], [2, 6], [5]], [[0], [4], [1], [3, 7], [2, 6], [5]], [[0, 4], [1, 3, 7], [2, 6], [5]]] :=
  of_decide_eq_true checkedBatch655.2.2.1

theorem next658 : fastNext 5 [0, 1, 4, 3, 2, 7, 6, 5] = [[[0, 1, 4], [3], [2], [7], [6], [5]], [[0, 1], [4], [3], [2, 7], [6], [5]], [[0], [1, 4], [3], [2, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch655.2.2.2.1

theorem checked659 : fastSearch 5 11 [4, 1, 3, 0, 7, 2, 6, 5] = out659 :=
  of_decide_eq_true checkedBatch655.2.2.2.2

end MarkedDeterminantCoverage5
