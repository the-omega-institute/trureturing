/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction34
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction34.checked680
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out680 : List Schedule := []

def out681 : List Schedule := []

def out683 : List Schedule := []

def out684 : List Schedule := []

private theorem checkedBatch680 :
    (decide (fastSearch 0 10 [5, 0, 2, 1, 7, 4, 6, 3] = out680) = true) ∧
    (decide (fastSearch 0 10 [5, 0, 7, 4, 2, 1, 6, 3] = out681) = true) ∧
    (decide (fastNext 0 [0, 5, 1, 2, 4, 7, 3, 6] = [[[0], [5], [1, 2, 4], [7], [3], [6]],
      [[0, 5], [1, 2, 4], [7], [3], [6]],
      [[0], [5], [1, 2], [4, 7], [3], [6]],
      [[0], [5], [1], [2, 4, 7], [3], [6]],
      [[0, 5], [1], [2, 4, 7], [3], [6]],
      [[0, 5], [1, 2, 4, 7], [3], [6]],
      [[0], [5], [1, 2], [4], [7], [3, 6]],
      [[0], [5], [1], [2, 4], [7], [3, 6]],
      [[0], [5], [1], [2], [4, 7], [3, 6]],
      [[0, 5], [1, 2], [4, 7], [3, 6]],
      [[0, 5], [1, 2, 4, 7], [3, 6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 1, 4, 7, 2, 3, 6] = out683) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 5, 4, 7, 2, 6, 3] = out684) = true) := by decide +kernel

theorem checked680 : fastSearch 0 10 [5, 0, 2, 1, 7, 4, 6, 3] = out680 :=
  of_decide_eq_true checkedBatch680.1

theorem checked681 : fastSearch 0 10 [5, 0, 7, 4, 2, 1, 6, 3] = out681 :=
  of_decide_eq_true checkedBatch680.2.1

theorem next682 : fastNext 0 [0, 5, 1, 2, 4, 7, 3, 6] = [[[0], [5], [1, 2, 4], [7], [3], [6]], [[0, 5], [1, 2, 4], [7], [3], [6]], [[0], [5], [1, 2], [4, 7], [3], [6]], [[0], [5], [1], [2, 4, 7], [3], [6]], [[0, 5], [1], [2, 4, 7], [3], [6]], [[0, 5], [1, 2, 4, 7], [3], [6]], [[0], [5], [1, 2], [4], [7], [3, 6]], [[0], [5], [1], [2, 4], [7], [3, 6]], [[0], [5], [1], [2], [4, 7], [3, 6]], [[0, 5], [1, 2], [4, 7], [3, 6]], [[0, 5], [1, 2, 4, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch680.2.2.1

theorem checked683 : fastSearch 0 10 [0, 5, 1, 4, 7, 2, 3, 6] = out683 :=
  of_decide_eq_true checkedBatch680.2.2.2.1

theorem checked684 : fastSearch 0 10 [0, 1, 5, 4, 7, 2, 6, 3] = out684 :=
  of_decide_eq_true checkedBatch680.2.2.2.2

def out685 : List Schedule := []

def out687 : List Schedule := []

def out689 : List Schedule := []

private theorem checkedBatch685 :
    (decide (fastSearch 0 10 [5, 1, 0, 4, 7, 2, 6, 3] = out685) = true) ∧
    (decide (fastNext 0 [0, 1, 5, 4, 2, 7, 3, 6] = [[[0], [1, 5], [4], [2, 7], [3], [6]],
      [[0], [1, 5], [4], [2], [7], [3, 6]],
      [[0], [1], [5], [4], [2, 7], [3, 6]],
      [[0, 1, 5], [4], [2, 7], [3, 6]]]) = true) ∧
    (decide (fastSearch 0 11 [5, 1, 0, 4, 2, 7, 3, 6] = out687) = true) ∧
    (decide (fastNext 0 [0, 1, 5, 2, 4, 3, 7, 6] = [[[0], [1, 5], [2, 4], [3], [7], [6]],
      [[0], [1, 5], [2], [4], [3, 7], [6]],
      [[0], [1], [5], [2, 4], [3, 7], [6]],
      [[0, 1, 5], [2, 4], [3, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 12 [5, 2, 1, 0, 4, 3, 7, 6] = out689) = true) := by decide +kernel

theorem checked685 : fastSearch 0 10 [5, 1, 0, 4, 7, 2, 6, 3] = out685 :=
  of_decide_eq_true checkedBatch685.1

theorem next686 : fastNext 0 [0, 1, 5, 4, 2, 7, 3, 6] = [[[0], [1, 5], [4], [2, 7], [3], [6]], [[0], [1, 5], [4], [2], [7], [3, 6]], [[0], [1], [5], [4], [2, 7], [3, 6]], [[0, 1, 5], [4], [2, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch685.2.1

theorem checked687 : fastSearch 0 11 [5, 1, 0, 4, 2, 7, 3, 6] = out687 :=
  of_decide_eq_true checkedBatch685.2.2.1

theorem next688 : fastNext 0 [0, 1, 5, 2, 4, 3, 7, 6] = [[[0], [1, 5], [2, 4], [3], [7], [6]], [[0], [1, 5], [2], [4], [3, 7], [6]], [[0], [1], [5], [2, 4], [3, 7], [6]], [[0, 1, 5], [2, 4], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch685.2.2.2.1

theorem checked689 : fastSearch 0 12 [5, 2, 1, 0, 4, 3, 7, 6] = out689 :=
  of_decide_eq_true checkedBatch685.2.2.2.2

def out690 : List Schedule := []

def out691 : List Schedule := []

def out692 : List Schedule := []

def out693 : List Schedule := []

def out694 : List Schedule := []

private theorem checkedBatch690 :
    (decide (fastSearch 0 12 [0, 1, 2, 5, 4, 7, 6, 3] = out690) = true) ∧
    (decide (fastSearch 0 12 [1, 0, 2, 5, 4, 7, 6, 3] = out691) = true) ∧
    (decide (fastSearch 0 12 [2, 1, 0, 5, 4, 7, 6, 3] = out692) = true) ∧
    (decide (fastSearch 0 12 [0, 5, 2, 1, 4, 7, 6, 3] = out693) = true) ∧
    (decide (fastSearch 0 12 [5, 2, 1, 0, 4, 7, 6, 3] = out694) = true) := by decide +kernel

theorem checked690 : fastSearch 0 12 [0, 1, 2, 5, 4, 7, 6, 3] = out690 :=
  of_decide_eq_true checkedBatch690.1

theorem checked691 : fastSearch 0 12 [1, 0, 2, 5, 4, 7, 6, 3] = out691 :=
  of_decide_eq_true checkedBatch690.2.1

theorem checked692 : fastSearch 0 12 [2, 1, 0, 5, 4, 7, 6, 3] = out692 :=
  of_decide_eq_true checkedBatch690.2.2.1

theorem checked693 : fastSearch 0 12 [0, 5, 2, 1, 4, 7, 6, 3] = out693 :=
  of_decide_eq_true checkedBatch690.2.2.2.1

theorem checked694 : fastSearch 0 12 [5, 2, 1, 0, 4, 7, 6, 3] = out694 :=
  of_decide_eq_true checkedBatch690.2.2.2.2

def out696 : List Schedule := []

def out697 : List Schedule := []

def out698 : List Schedule := []

def out699 : List Schedule := []

private theorem checkedBatch695 :
    (decide (fastNext 0 [0, 1, 2, 5, 4, 3, 6, 7] = [[[0], [1, 2, 5], [4], [3], [6], [7]],
      [[0], [1, 2], [5], [4], [3, 6], [7]],
      [[0], [1], [2, 5], [4], [3, 6], [7]],
      [[0, 1, 2, 5], [4], [3, 6], [7]],
      [[0], [1, 2], [5], [4], [3], [6, 7]],
      [[0], [1], [2, 5], [4], [3], [6, 7]],
      [[0, 1, 2, 5], [4], [3], [6, 7]],
      [[0], [1], [2], [5], [4], [3, 6, 7]],
      [[0, 1], [2], [5], [4], [3, 6, 7]],
      [[0, 1, 2], [5], [4], [3, 6, 7]],
      [[0], [1, 2, 5], [4], [3, 6, 7]],
      [[0, 1, 2, 5], [4], [3, 6, 7]]]) = true) ∧
    (decide (fastSearch 0 13 [1, 0, 2, 5, 4, 3, 6, 7] = out696) = true) ∧
    (decide (fastSearch 0 13 [2, 1, 0, 5, 4, 3, 6, 7] = out697) = true) ∧
    (decide (fastSearch 0 13 [1, 0, 5, 4, 3, 2, 6, 7] = out698) = true) ∧
    (decide (fastSearch 0 13 [0, 5, 4, 3, 2, 1, 6, 7] = out699) = true) := by decide +kernel

theorem next695 : fastNext 0 [0, 1, 2, 5, 4, 3, 6, 7] = [[[0], [1, 2, 5], [4], [3], [6], [7]], [[0], [1, 2], [5], [4], [3, 6], [7]], [[0], [1], [2, 5], [4], [3, 6], [7]], [[0, 1, 2, 5], [4], [3, 6], [7]], [[0], [1, 2], [5], [4], [3], [6, 7]], [[0], [1], [2, 5], [4], [3], [6, 7]], [[0, 1, 2, 5], [4], [3], [6, 7]], [[0], [1], [2], [5], [4], [3, 6, 7]], [[0, 1], [2], [5], [4], [3, 6, 7]], [[0, 1, 2], [5], [4], [3, 6, 7]], [[0], [1, 2, 5], [4], [3, 6, 7]], [[0, 1, 2, 5], [4], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch695.1

theorem checked696 : fastSearch 0 13 [1, 0, 2, 5, 4, 3, 6, 7] = out696 :=
  of_decide_eq_true checkedBatch695.2.1

theorem checked697 : fastSearch 0 13 [2, 1, 0, 5, 4, 3, 6, 7] = out697 :=
  of_decide_eq_true checkedBatch695.2.2.1

theorem checked698 : fastSearch 0 13 [1, 0, 5, 4, 3, 2, 6, 7] = out698 :=
  of_decide_eq_true checkedBatch695.2.2.2.1

theorem checked699 : fastSearch 0 13 [0, 5, 4, 3, 2, 1, 6, 7] = out699 :=
  of_decide_eq_true checkedBatch695.2.2.2.2

end MarkedDeterminantCoverage0
