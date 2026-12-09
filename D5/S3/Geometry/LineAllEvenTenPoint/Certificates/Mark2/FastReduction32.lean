/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction32
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction32.checked640
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out640 : List Schedule := []

def out641 : List Schedule := []

def out643 : List Schedule := []

private theorem checkedBatch640 :
    (decide (fastSearch 2 11 [2, 1, 0, 7, 4, 6, 3, 5] = out640) = true) ∧
    (decide (fastSearch 2 11 [2, 0, 7, 1, 4, 6, 3, 5] = out641) = true) ∧
    (decide (fastNext 2 [2, 0, 1, 7, 4, 3, 6, 5] = [[[2], [0, 1, 7], [4], [3], [6], [5]],
      [[2], [0, 1], [7], [4], [3, 6], [5]],
      [[2], [0], [1, 7], [4], [3, 6], [5]]]) = true) ∧
    (decide (fastSearch 2 12 [2, 0, 7, 4, 3, 1, 6, 5] = out643) = true) ∧
    (decide (fastNext 2 [0, 2, 1, 3, 4, 7, 6, 5] = [[[0], [2], [1, 3, 4], [7], [6], [5]],
      [[0, 2], [1, 3, 4], [7], [6], [5]],
      [[0], [2], [1, 3], [4, 7], [6], [5]],
      [[0], [2], [1], [3, 4, 7], [6], [5]],
      [[0, 2], [1], [3, 4, 7], [6], [5]],
      [[0, 2], [1, 3, 4, 7], [6], [5]]]) = true) := by decide +kernel

theorem checked640 : fastSearch 2 11 [2, 1, 0, 7, 4, 6, 3, 5] = out640 :=
  of_decide_eq_true checkedBatch640.1

theorem checked641 : fastSearch 2 11 [2, 0, 7, 1, 4, 6, 3, 5] = out641 :=
  of_decide_eq_true checkedBatch640.2.1

theorem next642 : fastNext 2 [2, 0, 1, 7, 4, 3, 6, 5] = [[[2], [0, 1, 7], [4], [3], [6], [5]], [[2], [0, 1], [7], [4], [3, 6], [5]], [[2], [0], [1, 7], [4], [3, 6], [5]]] :=
  of_decide_eq_true checkedBatch640.2.2.1

theorem checked643 : fastSearch 2 12 [2, 0, 7, 4, 3, 1, 6, 5] = out643 :=
  of_decide_eq_true checkedBatch640.2.2.2.1

theorem next644 : fastNext 2 [0, 2, 1, 3, 4, 7, 6, 5] = [[[0], [2], [1, 3, 4], [7], [6], [5]], [[0, 2], [1, 3, 4], [7], [6], [5]], [[0], [2], [1, 3], [4, 7], [6], [5]], [[0], [2], [1], [3, 4, 7], [6], [5]], [[0, 2], [1], [3, 4, 7], [6], [5]], [[0, 2], [1, 3, 4, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch640.2.2.2.2

def out645 : List Schedule := []

def out646 : List Schedule := []

def out647 : List Schedule := []

def out648 : List Schedule := []

private theorem checkedBatch645 :
    (decide (fastSearch 2 12 [2, 1, 4, 3, 0, 7, 6, 5] = out645) = true) ∧
    (decide (fastSearch 2 11 [2, 3, 1, 7, 0, 4, 6, 5] = out646) = true) ∧
    (decide (fastSearch 2 11 [2, 3, 1, 0, 7, 6, 4, 5] = out647) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 3, 7, 0, 6, 4, 5] = out648) = true) ∧
    (decide (fastNext 2 [2, 1, 3, 0, 7, 4, 6, 5] = [[[2], [1, 3], [0, 7], [4], [6], [5]],
      [[2], [1, 3], [0], [7], [4, 6], [5]],
      [[2], [1], [3], [0, 7], [4, 6], [5]]]) = true) := by decide +kernel

theorem checked645 : fastSearch 2 12 [2, 1, 4, 3, 0, 7, 6, 5] = out645 :=
  of_decide_eq_true checkedBatch645.1

theorem checked646 : fastSearch 2 11 [2, 3, 1, 7, 0, 4, 6, 5] = out646 :=
  of_decide_eq_true checkedBatch645.2.1

theorem checked647 : fastSearch 2 11 [2, 3, 1, 0, 7, 6, 4, 5] = out647 :=
  of_decide_eq_true checkedBatch645.2.2.1

theorem checked648 : fastSearch 2 11 [2, 1, 3, 7, 0, 6, 4, 5] = out648 :=
  of_decide_eq_true checkedBatch645.2.2.2.1

theorem next649 : fastNext 2 [2, 1, 3, 0, 7, 4, 6, 5] = [[[2], [1, 3], [0, 7], [4], [6], [5]], [[2], [1, 3], [0], [7], [4, 6], [5]], [[2], [1], [3], [0, 7], [4, 6], [5]]] :=
  of_decide_eq_true checkedBatch645.2.2.2.2

def out651 : List Schedule := []

def out652 : List Schedule := []

def out653 : List Schedule := []

def out654 : List Schedule := []

private theorem checkedBatch650 :
    (decide (fastNext 2 [2, 1, 0, 3, 4, 7, 6, 5] = [[[2], [1], [0, 3, 4], [7], [6], [5]],
      [[2], [1], [0, 3], [4, 7], [6], [5]],
      [[2], [1], [0], [3, 4, 7], [6], [5]]]) = true) ∧
    (decide (fastSearch 2 12 [3, 1, 0, 2, 4, 7, 6, 5] = out651) = true) ∧
    (decide (fastSearch 2 12 [3, 1, 0, 4, 2, 7, 6, 5] = out652) = true) ∧
    (decide (fastSearch 2 12 [1, 0, 3, 2, 7, 4, 6, 5] = out653) = true) ∧
    (decide (fastSearch 2 11 [0, 3, 7, 2, 1, 4, 6, 5] = out654) = true) := by decide +kernel

theorem next650 : fastNext 2 [2, 1, 0, 3, 4, 7, 6, 5] = [[[2], [1], [0, 3, 4], [7], [6], [5]], [[2], [1], [0, 3], [4, 7], [6], [5]], [[2], [1], [0], [3, 4, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch650.1

theorem checked651 : fastSearch 2 12 [3, 1, 0, 2, 4, 7, 6, 5] = out651 :=
  of_decide_eq_true checkedBatch650.2.1

theorem checked652 : fastSearch 2 12 [3, 1, 0, 4, 2, 7, 6, 5] = out652 :=
  of_decide_eq_true checkedBatch650.2.2.1

theorem checked653 : fastSearch 2 12 [1, 0, 3, 2, 7, 4, 6, 5] = out653 :=
  of_decide_eq_true checkedBatch650.2.2.2.1

theorem checked654 : fastSearch 2 11 [0, 3, 7, 2, 1, 4, 6, 5] = out654 :=
  of_decide_eq_true checkedBatch650.2.2.2.2

def out655 : List Schedule := []

def out656 : List Schedule := []

def out658 : List Schedule := []

private theorem checkedBatch655 :
    (decide (fastSearch 2 11 [3, 0, 1, 2, 7, 6, 4, 5] = out655) = true) ∧
    (decide (fastSearch 2 11 [3, 0, 7, 2, 1, 6, 4, 5] = out656) = true) ∧
    (decide (fastNext 2 [0, 3, 1, 2, 7, 4, 6, 5] = [[[0], [3], [1, 2, 7], [4], [6], [5]],
      [[0, 3], [1], [2], [7], [4, 6], [5]],
      [[0, 3], [1, 2, 7], [4, 6], [5]]]) = true) ∧
    (decide (fastSearch 2 12 [3, 1, 0, 7, 4, 2, 6, 5] = out658) = true) ∧
    (decide (fastNext 2 [0, 1, 3, 2, 4, 7, 6, 5] = [[[0, 1, 3], [2], [4], [7], [6], [5]],
      [[0, 1, 3], [2, 4], [7], [6], [5]],
      [[0, 1], [3], [2], [4, 7], [6], [5]],
      [[0], [1, 3], [2], [4, 7], [6], [5]],
      [[0, 1, 3], [2, 4, 7], [6], [5]]]) = true) := by decide +kernel

theorem checked655 : fastSearch 2 11 [3, 0, 1, 2, 7, 6, 4, 5] = out655 :=
  of_decide_eq_true checkedBatch655.1

theorem checked656 : fastSearch 2 11 [3, 0, 7, 2, 1, 6, 4, 5] = out656 :=
  of_decide_eq_true checkedBatch655.2.1

theorem next657 : fastNext 2 [0, 3, 1, 2, 7, 4, 6, 5] = [[[0], [3], [1, 2, 7], [4], [6], [5]], [[0, 3], [1], [2], [7], [4, 6], [5]], [[0, 3], [1, 2, 7], [4, 6], [5]]] :=
  of_decide_eq_true checkedBatch655.2.2.1

theorem checked658 : fastSearch 2 12 [3, 1, 0, 7, 4, 2, 6, 5] = out658 :=
  of_decide_eq_true checkedBatch655.2.2.2.1

theorem next659 : fastNext 2 [0, 1, 3, 2, 4, 7, 6, 5] = [[[0, 1, 3], [2], [4], [7], [6], [5]], [[0, 1, 3], [2, 4], [7], [6], [5]], [[0, 1], [3], [2], [4, 7], [6], [5]], [[0], [1, 3], [2], [4, 7], [6], [5]], [[0, 1, 3], [2, 4, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch655.2.2.2.2

end MarkedDeterminantCoverage2
