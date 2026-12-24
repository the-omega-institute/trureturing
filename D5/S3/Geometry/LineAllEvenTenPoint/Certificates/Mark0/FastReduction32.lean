/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction32
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction32.checked640
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out640 : List Schedule := []

def out641 : List Schedule := []

def out642 : List Schedule := []

def out644 : List Schedule := []

private theorem checkedBatch640 :
    (decide (fastSearch 0 11 [0, 2, 5, 1, 4, 6, 7, 3] = out640) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 1, 5, 6, 4, 7, 3] = out641) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 5, 1, 6, 4, 7, 3] = out642) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 5, 4, 6, 3, 7] = [[[0], [2], [1, 5], [4, 6], [3], [7]],
      [[0], [2], [1, 5], [4], [6], [3, 7]],
      [[0], [2], [1], [5], [4, 6], [3, 7]],
      [[0, 2], [1, 5], [4, 6], [3, 7]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 5, 1, 4, 2, 6, 3, 7] = out644) = true) := by decide +kernel

theorem checked640 : fastSearch 0 11 [0, 2, 5, 1, 4, 6, 7, 3] = out640 :=
  of_decide_eq_true checkedBatch640.1

theorem checked641 : fastSearch 0 11 [0, 2, 1, 5, 6, 4, 7, 3] = out641 :=
  of_decide_eq_true checkedBatch640.2.1

theorem checked642 : fastSearch 0 11 [2, 0, 5, 1, 6, 4, 7, 3] = out642 :=
  of_decide_eq_true checkedBatch640.2.2.1

theorem next643 : fastNext 0 [0, 2, 1, 5, 4, 6, 3, 7] = [[[0], [2], [1, 5], [4, 6], [3], [7]], [[0], [2], [1, 5], [4], [6], [3, 7]], [[0], [2], [1], [5], [4, 6], [3, 7]], [[0, 2], [1, 5], [4, 6], [3, 7]]] :=
  of_decide_eq_true checkedBatch640.2.2.2.1

theorem checked644 : fastSearch 0 11 [0, 5, 1, 4, 2, 6, 3, 7] = out644 :=
  of_decide_eq_true checkedBatch640.2.2.2.2

def out645 : List Schedule := []

def out646 : List Schedule := []

def out647 : List Schedule := []

def out648 : List Schedule := []

def out649 : List Schedule := []

private theorem checkedBatch645 :
    (decide (fastSearch 0 11 [0, 5, 1, 2, 6, 4, 3, 7] = out645) = true) ∧
    (decide (fastSearch 0 11 [0, 1, 5, 6, 4, 2, 3, 7] = out646) = true) ∧
    (decide (fastSearch 0 11 [1, 0, 5, 6, 4, 2, 3, 7] = out647) = true) ∧
    (decide (fastSearch 0 11 [5, 1, 0, 6, 4, 2, 3, 7] = out648) = true) ∧
    (decide (fastSearch 0 11 [0, 5, 1, 2, 4, 6, 7, 3] = out649) = true) := by decide +kernel

theorem checked645 : fastSearch 0 11 [0, 5, 1, 2, 6, 4, 3, 7] = out645 :=
  of_decide_eq_true checkedBatch645.1

theorem checked646 : fastSearch 0 11 [0, 1, 5, 6, 4, 2, 3, 7] = out646 :=
  of_decide_eq_true checkedBatch645.2.1

theorem checked647 : fastSearch 0 11 [1, 0, 5, 6, 4, 2, 3, 7] = out647 :=
  of_decide_eq_true checkedBatch645.2.2.1

theorem checked648 : fastSearch 0 11 [5, 1, 0, 6, 4, 2, 3, 7] = out648 :=
  of_decide_eq_true checkedBatch645.2.2.2.1

theorem checked649 : fastSearch 0 11 [0, 5, 1, 2, 4, 6, 7, 3] = out649 :=
  of_decide_eq_true checkedBatch645.2.2.2.2

def out650 : List Schedule := []

def out651 : List Schedule := []

def out652 : List Schedule := []

def out653 : List Schedule := []

def out654 : List Schedule := []

private theorem checkedBatch650 :
    (decide (fastSearch 0 11 [0, 1, 5, 4, 2, 6, 7, 3] = out650) = true) ∧
    (decide (fastSearch 0 11 [5, 1, 0, 4, 2, 6, 7, 3] = out651) = true) ∧
    (decide (fastSearch 0 11 [0, 1, 5, 2, 6, 4, 7, 3] = out652) = true) ∧
    (decide (fastSearch 0 11 [5, 1, 0, 2, 6, 4, 7, 3] = out653) = true) ∧
    (decide (fastSearch 0 11 [0, 5, 1, 6, 4, 2, 7, 3] = out654) = true) := by decide +kernel

theorem checked650 : fastSearch 0 11 [0, 1, 5, 4, 2, 6, 7, 3] = out650 :=
  of_decide_eq_true checkedBatch650.1

theorem checked651 : fastSearch 0 11 [5, 1, 0, 4, 2, 6, 7, 3] = out651 :=
  of_decide_eq_true checkedBatch650.2.1

theorem checked652 : fastSearch 0 11 [0, 1, 5, 2, 6, 4, 7, 3] = out652 :=
  of_decide_eq_true checkedBatch650.2.2.1

theorem checked653 : fastSearch 0 11 [5, 1, 0, 2, 6, 4, 7, 3] = out653 :=
  of_decide_eq_true checkedBatch650.2.2.2.1

theorem checked654 : fastSearch 0 11 [0, 5, 1, 6, 4, 2, 7, 3] = out654 :=
  of_decide_eq_true checkedBatch650.2.2.2.2

def out655 : List Schedule := []

def out657 : List Schedule := []

def out658 : List Schedule := []

def out659 : List Schedule := []

private theorem checkedBatch655 :
    (decide (fastSearch 0 11 [5, 1, 0, 6, 4, 2, 7, 3] = out655) = true) ∧
    (decide (fastNext 0 [0, 1, 5, 2, 4, 6, 3, 7] = [[[0], [1, 5], [2, 4], [6], [3], [7]],
      [[0], [1, 5], [2], [4, 6], [3], [7]],
      [[0], [1], [5], [2, 4, 6], [3], [7]],
      [[0, 1], [5], [2, 4, 6], [3], [7]],
      [[0, 1, 5], [2, 4, 6], [3], [7]],
      [[0], [1, 5], [2], [4], [6], [3, 7]],
      [[0], [1], [5], [2, 4], [6], [3, 7]],
      [[0, 1, 5], [2, 4], [6], [3, 7]],
      [[0], [1], [5], [2], [4, 6], [3, 7]],
      [[0, 1, 5], [2], [4, 6], [3, 7]],
      [[0], [1, 5], [2, 4, 6], [3, 7]],
      [[0, 1, 5], [2, 4, 6], [3, 7]]]) = true) ∧
    (decide (fastSearch 0 12 [5, 2, 1, 0, 4, 6, 3, 7] = out657) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 2, 4, 1, 7, 3, 6] = out658) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 2, 1, 7, 4, 3, 6] = out659) = true) := by decide +kernel

theorem checked655 : fastSearch 0 11 [5, 1, 0, 6, 4, 2, 7, 3] = out655 :=
  of_decide_eq_true checkedBatch655.1

theorem next656 : fastNext 0 [0, 1, 5, 2, 4, 6, 3, 7] = [[[0], [1, 5], [2, 4], [6], [3], [7]], [[0], [1, 5], [2], [4, 6], [3], [7]], [[0], [1], [5], [2, 4, 6], [3], [7]], [[0, 1], [5], [2, 4, 6], [3], [7]], [[0, 1, 5], [2, 4, 6], [3], [7]], [[0], [1, 5], [2], [4], [6], [3, 7]], [[0], [1], [5], [2, 4], [6], [3, 7]], [[0, 1, 5], [2, 4], [6], [3, 7]], [[0], [1], [5], [2], [4, 6], [3, 7]], [[0, 1, 5], [2], [4, 6], [3, 7]], [[0], [1, 5], [2, 4, 6], [3, 7]], [[0, 1, 5], [2, 4, 6], [3, 7]]] :=
  of_decide_eq_true checkedBatch655.2.1

theorem checked657 : fastSearch 0 12 [5, 2, 1, 0, 4, 6, 3, 7] = out657 :=
  of_decide_eq_true checkedBatch655.2.2.1

theorem checked658 : fastSearch 0 10 [0, 5, 2, 4, 1, 7, 3, 6] = out658 :=
  of_decide_eq_true checkedBatch655.2.2.2.1

theorem checked659 : fastSearch 0 10 [0, 5, 2, 1, 7, 4, 3, 6] = out659 :=
  of_decide_eq_true checkedBatch655.2.2.2.2

end MarkedDeterminantCoverage0
