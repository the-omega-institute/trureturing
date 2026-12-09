/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction34
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction34.checked680
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out680 : List Schedule := []

def out681 : List Schedule := []

def out682 : List Schedule := []

def out683 : List Schedule := []

def out684 : List Schedule := []

private theorem checkedBatch680 :
    (decide (fastSearch 7 10 [4, 1, 0, 3, 6, 5, 2, 7] = out680) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 3, 0, 6, 5, 2, 7] = out681) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 0, 6, 5, 3, 2, 7] = out682) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 5, 3, 0, 6, 7, 2] = out683) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 3, 0, 6, 5, 7, 2] = out684) = true) := by decide +kernel

theorem checked680 : fastSearch 7 10 [4, 1, 0, 3, 6, 5, 2, 7] = out680 :=
  of_decide_eq_true checkedBatch680.1

theorem checked681 : fastSearch 7 10 [1, 4, 3, 0, 6, 5, 2, 7] = out681 :=
  of_decide_eq_true checkedBatch680.2.1

theorem checked682 : fastSearch 7 10 [1, 4, 0, 6, 5, 3, 2, 7] = out682 :=
  of_decide_eq_true checkedBatch680.2.2.1

theorem checked683 : fastSearch 7 10 [1, 4, 5, 3, 0, 6, 7, 2] = out683 :=
  of_decide_eq_true checkedBatch680.2.2.2.1

theorem checked684 : fastSearch 7 10 [4, 1, 3, 0, 6, 5, 7, 2] = out684 :=
  of_decide_eq_true checkedBatch680.2.2.2.2

def out685 : List Schedule := []

def out686 : List Schedule := []

def out687 : List Schedule := []

def out689 : List Schedule := []

private theorem checkedBatch685 :
    (decide (fastSearch 7 10 [1, 4, 0, 6, 5, 3, 7, 2] = out685) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 6, 5, 3, 0, 7, 2] = out686) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 6, 5, 3, 0, 7, 2] = out687) = true) ∧
    (decide (fastNext 7 [1, 4, 0, 3, 5, 6, 2, 7] = [[[1, 4], [0, 3], [5], [6], [2], [7]],
      [[1, 4], [0], [3, 5], [6], [2], [7]],
      [[1], [4], [0, 3, 5], [6], [2], [7]],
      [[1, 4], [0], [3], [5, 6], [2], [7]],
      [[1], [4], [0, 3], [5, 6], [2], [7]],
      [[1], [4], [0], [3, 5, 6], [2], [7]],
      [[1], [4], [0, 3, 5], [6], [2, 7]],
      [[1, 4], [0, 3], [5, 6], [2, 7]],
      [[1], [4], [0], [3, 5, 6], [2, 7]],
      [[1], [4], [0, 3, 5, 6], [2, 7]],
      [[1, 4], [0, 3, 5, 6], [2, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [1, 0, 4, 5, 3, 6, 2, 7] = out689) = true) := by decide +kernel

theorem checked685 : fastSearch 7 10 [1, 4, 0, 6, 5, 3, 7, 2] = out685 :=
  of_decide_eq_true checkedBatch685.1

theorem checked686 : fastSearch 7 10 [1, 4, 6, 5, 3, 0, 7, 2] = out686 :=
  of_decide_eq_true checkedBatch685.2.1

theorem checked687 : fastSearch 7 10 [4, 1, 6, 5, 3, 0, 7, 2] = out687 :=
  of_decide_eq_true checkedBatch685.2.2.1

theorem next688 : fastNext 7 [1, 4, 0, 3, 5, 6, 2, 7] = [[[1, 4], [0, 3], [5], [6], [2], [7]], [[1, 4], [0], [3, 5], [6], [2], [7]], [[1], [4], [0, 3, 5], [6], [2], [7]], [[1, 4], [0], [3], [5, 6], [2], [7]], [[1], [4], [0, 3], [5, 6], [2], [7]], [[1], [4], [0], [3, 5, 6], [2], [7]], [[1], [4], [0, 3, 5], [6], [2, 7]], [[1, 4], [0, 3], [5, 6], [2, 7]], [[1], [4], [0], [3, 5, 6], [2, 7]], [[1], [4], [0, 3, 5, 6], [2, 7]], [[1, 4], [0, 3, 5, 6], [2, 7]]] :=
  of_decide_eq_true checkedBatch685.2.2.2.1

theorem checked689 : fastSearch 7 11 [1, 0, 4, 5, 3, 6, 2, 7] = out689 :=
  of_decide_eq_true checkedBatch685.2.2.2.2

def out690 : List Schedule := []

def out692 : List Schedule := []

def out693 : List Schedule := []

def out694 : List Schedule := []

private theorem checkedBatch690 :
    (decide (fastSearch 7 11 [1, 4, 0, 5, 3, 7, 6, 2] = out690) = true) ∧
    (decide (fastNext 7 [1, 0, 4, 3, 5, 2, 6, 7] = [[[1], [0, 4], [3, 5], [2], [6], [7]],
      [[1], [0, 4], [3], [5], [2, 6], [7]],
      [[1], [0], [4], [3, 5], [2, 6], [7]],
      [[1], [0, 4], [3, 5], [2, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [4, 0, 3, 1, 5, 2, 6, 7] = out692) = true) ∧
    (decide (fastSearch 7 11 [4, 0, 1, 5, 3, 2, 6, 7] = out693) = true) ∧
    (decide (fastSearch 7 11 [0, 4, 5, 3, 1, 2, 6, 7] = out694) = true) := by decide +kernel

theorem checked690 : fastSearch 7 11 [1, 4, 0, 5, 3, 7, 6, 2] = out690 :=
  of_decide_eq_true checkedBatch690.1

theorem next691 : fastNext 7 [1, 0, 4, 3, 5, 2, 6, 7] = [[[1], [0, 4], [3, 5], [2], [6], [7]], [[1], [0, 4], [3], [5], [2, 6], [7]], [[1], [0], [4], [3, 5], [2, 6], [7]], [[1], [0, 4], [3, 5], [2, 6, 7]]] :=
  of_decide_eq_true checkedBatch690.2.1

theorem checked692 : fastSearch 7 11 [4, 0, 3, 1, 5, 2, 6, 7] = out692 :=
  of_decide_eq_true checkedBatch690.2.2.1

theorem checked693 : fastSearch 7 11 [4, 0, 1, 5, 3, 2, 6, 7] = out693 :=
  of_decide_eq_true checkedBatch690.2.2.2.1

theorem checked694 : fastSearch 7 11 [0, 4, 5, 3, 1, 2, 6, 7] = out694 :=
  of_decide_eq_true checkedBatch690.2.2.2.2

def out695 : List Schedule := []

def out696 : List Schedule := []

def out697 : List Schedule := []

def out698 : List Schedule := []

def out699 : List Schedule := []

private theorem checkedBatch695 :
    (decide (fastSearch 7 11 [4, 0, 1, 3, 5, 6, 2, 7] = out695) = true) ∧
    (decide (fastSearch 7 11 [0, 4, 3, 1, 5, 6, 2, 7] = out696) = true) ∧
    (decide (fastSearch 7 11 [0, 4, 1, 5, 3, 6, 2, 7] = out697) = true) ∧
    (decide (fastSearch 7 11 [4, 0, 5, 3, 1, 6, 2, 7] = out698) = true) ∧
    (decide (fastSearch 7 11 [0, 4, 5, 3, 1, 2, 7, 6] = out699) = true) := by decide +kernel

theorem checked695 : fastSearch 7 11 [4, 0, 1, 3, 5, 6, 2, 7] = out695 :=
  of_decide_eq_true checkedBatch695.1

theorem checked696 : fastSearch 7 11 [0, 4, 3, 1, 5, 6, 2, 7] = out696 :=
  of_decide_eq_true checkedBatch695.2.1

theorem checked697 : fastSearch 7 11 [0, 4, 1, 5, 3, 6, 2, 7] = out697 :=
  of_decide_eq_true checkedBatch695.2.2.1

theorem checked698 : fastSearch 7 11 [4, 0, 5, 3, 1, 6, 2, 7] = out698 :=
  of_decide_eq_true checkedBatch695.2.2.2.1

theorem checked699 : fastSearch 7 11 [0, 4, 5, 3, 1, 2, 7, 6] = out699 :=
  of_decide_eq_true checkedBatch695.2.2.2.2

end MarkedDeterminantCoverage7
