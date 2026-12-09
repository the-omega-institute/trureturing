/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction34
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction34.checked680
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out680 : List Schedule := []

def out681 : List Schedule := []

def out682 : List Schedule := []

def out684 : List Schedule := []

private theorem checkedBatch680 :
    (decide (fastSearch 4 10 [1, 6, 3, 0, 5, 4, 2, 7] = out680) = true) ∧
    (decide (fastSearch 4 10 [1, 3, 0, 6, 4, 5, 7, 2] = out681) = true) ∧
    (decide (fastSearch 4 10 [1, 0, 6, 3, 4, 5, 7, 2] = out682) = true) ∧
    (decide (fastNext 4 [1, 0, 3, 6, 4, 5, 2, 7] = [[[1], [0, 3, 6], [4], [5], [2], [7]],
      [[1], [0, 3, 6], [4, 5], [2], [7]],
      [[1], [0, 3], [6], [4], [5], [2, 7]],
      [[1], [0], [3, 6], [4], [5], [2, 7]]]) = true) ∧
    (decide (fastSearch 4 9 [3, 0, 6, 5, 4, 1, 2, 7] = out684) = true) := by decide +kernel

theorem checked680 : fastSearch 4 10 [1, 6, 3, 0, 5, 4, 2, 7] = out680 :=
  of_decide_eq_true checkedBatch680.1

theorem checked681 : fastSearch 4 10 [1, 3, 0, 6, 4, 5, 7, 2] = out681 :=
  of_decide_eq_true checkedBatch680.2.1

theorem checked682 : fastSearch 4 10 [1, 0, 6, 3, 4, 5, 7, 2] = out682 :=
  of_decide_eq_true checkedBatch680.2.2.1

theorem next683 : fastNext 4 [1, 0, 3, 6, 4, 5, 2, 7] = [[[1], [0, 3, 6], [4], [5], [2], [7]], [[1], [0, 3, 6], [4, 5], [2], [7]], [[1], [0, 3], [6], [4], [5], [2, 7]], [[1], [0], [3, 6], [4], [5], [2, 7]]] :=
  of_decide_eq_true checkedBatch680.2.2.2.1

theorem checked684 : fastSearch 4 9 [3, 0, 6, 5, 4, 1, 2, 7] = out684 :=
  of_decide_eq_true checkedBatch680.2.2.2.2

def out685 : List Schedule := []

def out686 : List Schedule := []

def out688 : List Schedule := []

def out689 : List Schedule := []

private theorem checkedBatch685 :
    (decide (fastSearch 4 9 [3, 6, 0, 1, 4, 5, 7, 2] = out685) = true) ∧
    (decide (fastSearch 4 9 [3, 6, 0, 5, 4, 1, 7, 2] = out686) = true) ∧
    (decide (fastNext 4 [3, 0, 6, 1, 4, 5, 2, 7] = [[[3], [0], [6], [1, 4, 5], [2], [7]],
      [[3], [0, 6], [1], [4], [5], [2, 7]],
      [[3], [0, 6], [1, 4, 5], [2, 7]]]) = true) ∧
    (decide (fastSearch 4 10 [3, 0, 1, 6, 4, 5, 7, 2] = out688) = true) ∧
    (decide (fastSearch 4 9 [6, 3, 0, 1, 4, 5, 7, 2] = out689) = true) := by decide +kernel

theorem checked685 : fastSearch 4 9 [3, 6, 0, 1, 4, 5, 7, 2] = out685 :=
  of_decide_eq_true checkedBatch685.1

theorem checked686 : fastSearch 4 9 [3, 6, 0, 5, 4, 1, 7, 2] = out686 :=
  of_decide_eq_true checkedBatch685.2.1

theorem next687 : fastNext 4 [3, 0, 6, 1, 4, 5, 2, 7] = [[[3], [0], [6], [1, 4, 5], [2], [7]], [[3], [0, 6], [1], [4], [5], [2, 7]], [[3], [0, 6], [1, 4, 5], [2, 7]]] :=
  of_decide_eq_true checkedBatch685.2.2.1

theorem checked688 : fastSearch 4 10 [3, 0, 1, 6, 4, 5, 7, 2] = out688 :=
  of_decide_eq_true checkedBatch685.2.2.2.1

theorem checked689 : fastSearch 4 9 [6, 3, 0, 1, 4, 5, 7, 2] = out689 :=
  of_decide_eq_true checkedBatch685.2.2.2.2

def out690 : List Schedule := [[[[6], [3], [0], [4], [1, 5, 7], [2]], [[6], [3], [0, 4, 7], [5], [1], [2]], [[6], [3, 7], [4], [0, 5], [1], [2]], [[6, 7], [3, 4, 5], [0, 1, 2]]], [[[6], [3], [0], [4], [1, 5, 7], [2]], [[6], [3], [0, 4, 7], [5], [1], [2]], [[6], [3], [7], [4], [0, 5], [1, 2]], [[6], [3, 7], [4], [5], [0, 2], [1]], [[6], [7], [3, 4, 5], [2], [0], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]], [[[6], [3], [0], [4], [1, 5, 7], [2]], [[6], [3], [0, 4, 7], [5], [1], [2]], [[6], [3], [7], [4], [0, 5], [1, 2]], [[6], [3, 7], [4], [5], [0, 2], [1]], [[6, 7], [3], [4], [5], [2], [0, 1]], [[7], [6], [3, 4, 5], [2], [1], [0]]], [[[6], [3], [0], [4], [1, 5, 7], [2]], [[6], [3], [0, 4, 7], [5], [1], [2]], [[6], [3], [7], [4], [0, 5], [1, 2]], [[6], [3, 7], [4], [5], [0, 2], [1]], [[6, 7], [3, 4, 5], [2], [0, 1]]]]

def out691 : List Schedule := []

def out692 : List Schedule := []

def out693 : List Schedule := []

def out694 : List Schedule := []

private theorem checkedBatch690 :
    (decide (fastSearch 4 9 [6, 3, 0, 4, 1, 5, 7, 2] = out690) = true) ∧
    (decide (fastSearch 4 9 [6, 3, 0, 1, 5, 4, 7, 2] = out691) = true) ∧
    (decide (fastSearch 4 9 [0, 3, 6, 5, 4, 1, 7, 2] = out692) = true) ∧
    (decide (fastSearch 4 9 [6, 3, 0, 5, 4, 1, 7, 2] = out693) = true) ∧
    (decide (fastSearch 4 9 [3, 0, 6, 1, 4, 7, 5, 2] = out694) = true) := by decide +kernel

theorem checked690 : fastSearch 4 9 [6, 3, 0, 4, 1, 5, 7, 2] = out690 :=
  of_decide_eq_true checkedBatch690.1

theorem checked691 : fastSearch 4 9 [6, 3, 0, 1, 5, 4, 7, 2] = out691 :=
  of_decide_eq_true checkedBatch690.2.1

theorem checked692 : fastSearch 4 9 [0, 3, 6, 5, 4, 1, 7, 2] = out692 :=
  of_decide_eq_true checkedBatch690.2.2.1

theorem checked693 : fastSearch 4 9 [6, 3, 0, 5, 4, 1, 7, 2] = out693 :=
  of_decide_eq_true checkedBatch690.2.2.2.1

theorem checked694 : fastSearch 4 9 [3, 0, 6, 1, 4, 7, 5, 2] = out694 :=
  of_decide_eq_true checkedBatch690.2.2.2.2

def out695 : List Schedule := [[[[0], [6], [3], [1, 4, 7], [5], [2]], [[0, 6], [3, 7], [4], [1], [5], [2]], [[6], [0, 7], [3], [4], [1, 5], [2]], [[6, 7], [0, 3, 4, 5], [1], [2]], [[7], [6], [5], [4], [3], [0, 1, 2]]], [[[0], [6], [3], [1, 4, 7], [5], [2]], [[0, 6], [3], [7], [4], [1, 5], [2]], [[6], [0, 3, 7], [4], [5], [1], [2]], [[6], [7], [3], [0, 4, 5], [1], [2]], [[6, 7], [3, 5], [4], [0], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

def out696 : List Schedule := []

def out697 : List Schedule := []

def out698 : List Schedule := []

def out699 : List Schedule := []

private theorem checkedBatch695 :
    (decide (fastSearch 4 9 [0, 6, 3, 1, 4, 7, 5, 2] = out695) = true) ∧
    (decide (fastSearch 4 9 [6, 3, 0, 1, 7, 5, 4, 2] = out696) = true) ∧
    (decide (fastSearch 4 9 [3, 0, 6, 7, 5, 4, 1, 2] = out697) = true) ∧
    (decide (fastSearch 4 9 [0, 6, 3, 7, 5, 4, 1, 2] = out698) = true) ∧
    (decide (fastSearch 4 9 [6, 3, 0, 7, 5, 4, 1, 2] = out699) = true) := by decide +kernel

theorem checked695 : fastSearch 4 9 [0, 6, 3, 1, 4, 7, 5, 2] = out695 :=
  of_decide_eq_true checkedBatch695.1

theorem checked696 : fastSearch 4 9 [6, 3, 0, 1, 7, 5, 4, 2] = out696 :=
  of_decide_eq_true checkedBatch695.2.1

theorem checked697 : fastSearch 4 9 [3, 0, 6, 7, 5, 4, 1, 2] = out697 :=
  of_decide_eq_true checkedBatch695.2.2.1

theorem checked698 : fastSearch 4 9 [0, 6, 3, 7, 5, 4, 1, 2] = out698 :=
  of_decide_eq_true checkedBatch695.2.2.2.1

theorem checked699 : fastSearch 4 9 [6, 3, 0, 7, 5, 4, 1, 2] = out699 :=
  of_decide_eq_true checkedBatch695.2.2.2.2

end MarkedDeterminantCoverage4
