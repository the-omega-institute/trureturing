/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction34
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction34.checked680
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out680 : List Schedule := []

def out682 : List Schedule := []

private theorem checkedBatch680 :
    (decide (fastSearch 1 10 [1, 0, 3, 7, 5, 6, 2, 4] = out680) = true) ∧
    (decide (fastNext 1 [1, 0, 3, 5, 7, 2, 6, 4] = [[[1], [0, 3, 5], [7], [2], [6], [4]],
      [[1], [0, 3], [5, 7], [2], [6], [4]],
      [[1], [0], [3, 5, 7], [2], [6], [4]],
      [[1], [0, 3], [5], [7], [2, 6], [4]],
      [[1], [0], [3, 5], [7], [2, 6], [4]],
      [[1], [0], [3], [5, 7], [2, 6], [4]]]) = true) ∧
    (decide (fastSearch 1 11 [1, 5, 3, 0, 7, 2, 6, 4] = out682) = true) ∧
    (decide (fastNext 1 [1, 0, 3, 5, 2, 7, 4, 6] = [[[1], [0, 3, 5], [2], [7], [4], [6]],
      [[1], [0, 3], [5], [2, 7], [4], [6]],
      [[1], [0], [3, 5], [2, 7], [4], [6]],
      [[1], [0, 3], [5], [2], [7], [4, 6]],
      [[1], [0], [3, 5], [2], [7], [4, 6]],
      [[1], [0], [3], [5], [2, 7], [4, 6]],
      [[1], [0, 3, 5], [2, 7], [4, 6]]]) = true) ∧
    (decide (fastNext 1 [1, 0, 3, 2, 5, 4, 7, 6] = [[[1], [0, 3], [2, 5], [4], [7], [6]],
      [[1], [0, 3], [2], [5], [4, 7], [6]],
      [[1], [0], [3], [2, 5], [4, 7], [6]]]) = true) := by decide +kernel

theorem checked680 : fastSearch 1 10 [1, 0, 3, 7, 5, 6, 2, 4] = out680 :=
  of_decide_eq_true checkedBatch680.1

theorem next681 : fastNext 1 [1, 0, 3, 5, 7, 2, 6, 4] = [[[1], [0, 3, 5], [7], [2], [6], [4]], [[1], [0, 3], [5, 7], [2], [6], [4]], [[1], [0], [3, 5, 7], [2], [6], [4]], [[1], [0, 3], [5], [7], [2, 6], [4]], [[1], [0], [3, 5], [7], [2, 6], [4]], [[1], [0], [3], [5, 7], [2, 6], [4]]] :=
  of_decide_eq_true checkedBatch680.2.1

theorem checked682 : fastSearch 1 11 [1, 5, 3, 0, 7, 2, 6, 4] = out682 :=
  of_decide_eq_true checkedBatch680.2.2.1

theorem next683 : fastNext 1 [1, 0, 3, 5, 2, 7, 4, 6] = [[[1], [0, 3, 5], [2], [7], [4], [6]], [[1], [0, 3], [5], [2, 7], [4], [6]], [[1], [0], [3, 5], [2, 7], [4], [6]], [[1], [0, 3], [5], [2], [7], [4, 6]], [[1], [0], [3, 5], [2], [7], [4, 6]], [[1], [0], [3], [5], [2, 7], [4, 6]], [[1], [0, 3, 5], [2, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch680.2.2.2.1

theorem next684 : fastNext 1 [1, 0, 3, 2, 5, 4, 7, 6] = [[[1], [0, 3], [2, 5], [4], [7], [6]], [[1], [0, 3], [2], [5], [4, 7], [6]], [[1], [0], [3], [2, 5], [4, 7], [6]]] :=
  of_decide_eq_true checkedBatch680.2.2.2.2

def out685 : List Schedule := []

def out686 : List Schedule := []

def out687 : List Schedule := []

def out688 : List Schedule := []

def out689 : List Schedule := []

private theorem checkedBatch685 :
    (decide (fastSearch 1 13 [0, 3, 2, 1, 5, 4, 7, 6] = out685) = true) ∧
    (decide (fastSearch 1 13 [3, 2, 1, 0, 5, 4, 7, 6] = out686) = true) ∧
    (decide (fastSearch 1 13 [2, 1, 0, 5, 4, 3, 7, 6] = out687) = true) ∧
    (decide (fastSearch 1 13 [1, 0, 5, 4, 3, 2, 7, 6] = out688) = true) ∧
    (decide (fastSearch 1 13 [0, 5, 4, 3, 2, 1, 7, 6] = out689) = true) := by decide +kernel

theorem checked685 : fastSearch 1 13 [0, 3, 2, 1, 5, 4, 7, 6] = out685 :=
  of_decide_eq_true checkedBatch685.1

theorem checked686 : fastSearch 1 13 [3, 2, 1, 0, 5, 4, 7, 6] = out686 :=
  of_decide_eq_true checkedBatch685.2.1

theorem checked687 : fastSearch 1 13 [2, 1, 0, 5, 4, 3, 7, 6] = out687 :=
  of_decide_eq_true checkedBatch685.2.2.1

theorem checked688 : fastSearch 1 13 [1, 0, 5, 4, 3, 2, 7, 6] = out688 :=
  of_decide_eq_true checkedBatch685.2.2.2.1

theorem checked689 : fastSearch 1 13 [0, 5, 4, 3, 2, 1, 7, 6] = out689 :=
  of_decide_eq_true checkedBatch685.2.2.2.2

def out690 : List Schedule := []

def out691 : List Schedule := []

def out692 : List Schedule := []

def out693 : List Schedule := []

def out694 : List Schedule := []

private theorem checkedBatch690 :
    (decide (fastSearch 1 13 [5, 4, 3, 2, 1, 0, 7, 6] = out690) = true) ∧
    (decide (fastSearch 1 12 [4, 3, 2, 1, 0, 7, 6, 5] = out691) = true) ∧
    (decide (fastSearch 1 12 [0, 1, 3, 2, 7, 4, 6, 5] = out692) = true) ∧
    (decide (fastSearch 1 12 [3, 2, 1, 0, 7, 4, 6, 5] = out693) = true) ∧
    (decide (fastSearch 1 12 [0, 1, 2, 7, 4, 3, 6, 5] = out694) = true) := by decide +kernel

theorem checked690 : fastSearch 1 13 [5, 4, 3, 2, 1, 0, 7, 6] = out690 :=
  of_decide_eq_true checkedBatch690.1

theorem checked691 : fastSearch 1 12 [4, 3, 2, 1, 0, 7, 6, 5] = out691 :=
  of_decide_eq_true checkedBatch690.2.1

theorem checked692 : fastSearch 1 12 [0, 1, 3, 2, 7, 4, 6, 5] = out692 :=
  of_decide_eq_true checkedBatch690.2.2.1

theorem checked693 : fastSearch 1 12 [3, 2, 1, 0, 7, 4, 6, 5] = out693 :=
  of_decide_eq_true checkedBatch690.2.2.2.1

theorem checked694 : fastSearch 1 12 [0, 1, 2, 7, 4, 3, 6, 5] = out694 :=
  of_decide_eq_true checkedBatch690.2.2.2.2

def out695 : List Schedule := []

def out696 : List Schedule := []

def out697 : List Schedule := []

def out699 : List Schedule := []

private theorem checkedBatch695 :
    (decide (fastSearch 1 11 [1, 7, 2, 0, 4, 3, 6, 5] = out695) = true) ∧
    (decide (fastSearch 1 11 [1, 2, 0, 7, 4, 6, 3, 5] = out696) = true) ∧
    (decide (fastSearch 1 11 [1, 0, 7, 2, 4, 6, 3, 5] = out697) = true) ∧
    (decide (fastNext 1 [1, 0, 2, 7, 4, 3, 6, 5] = [[[1], [0, 2, 7], [4], [3], [6], [5]],
      [[1], [0, 2], [7], [4], [3, 6], [5]],
      [[1], [0], [2, 7], [4], [3, 6], [5]]]) = true) ∧
    (decide (fastSearch 1 12 [0, 2, 1, 7, 4, 3, 6, 5] = out699) = true) := by decide +kernel

theorem checked695 : fastSearch 1 11 [1, 7, 2, 0, 4, 3, 6, 5] = out695 :=
  of_decide_eq_true checkedBatch695.1

theorem checked696 : fastSearch 1 11 [1, 2, 0, 7, 4, 6, 3, 5] = out696 :=
  of_decide_eq_true checkedBatch695.2.1

theorem checked697 : fastSearch 1 11 [1, 0, 7, 2, 4, 6, 3, 5] = out697 :=
  of_decide_eq_true checkedBatch695.2.2.1

theorem next698 : fastNext 1 [1, 0, 2, 7, 4, 3, 6, 5] = [[[1], [0, 2, 7], [4], [3], [6], [5]], [[1], [0, 2], [7], [4], [3, 6], [5]], [[1], [0], [2, 7], [4], [3, 6], [5]]] :=
  of_decide_eq_true checkedBatch695.2.2.2.1

theorem checked699 : fastSearch 1 12 [0, 2, 1, 7, 4, 3, 6, 5] = out699 :=
  of_decide_eq_true checkedBatch695.2.2.2.2

end MarkedDeterminantCoverage1
