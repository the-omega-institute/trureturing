/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction40
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction40.checked800
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out800 : List Schedule := []

def out802 : List Schedule := []

def out803 : List Schedule := []

private theorem checkedBatch800 :
    (decide (fastSearch 7 10 [5, 1, 3, 0, 6, 2, 7, 4] = out800) = true) ∧
    (decide (fastNext 7 [1, 5, 0, 3, 2, 6, 4, 7] = [[[1, 5], [0, 3], [2], [6], [4], [7]],
      [[1, 5], [0], [3], [2, 6], [4], [7]],
      [[1], [5], [0, 3], [2, 6], [4], [7]],
      [[1, 5], [0, 3], [2, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [1, 0, 5, 3, 6, 4, 2, 7] = out802) = true) ∧
    (decide (fastSearch 7 11 [1, 5, 0, 3, 7, 6, 4, 2] = out803) = true) ∧
    (decide (fastNext 7 [1, 0, 5, 3, 2, 4, 6, 7] = [[[1], [0, 5], [3], [2, 4], [6], [7]],
      [[1], [0, 5], [3], [2], [4, 6], [7]],
      [[1], [0], [5], [3], [2, 4, 6], [7]],
      [[1], [0, 5], [3], [2, 4, 6, 7]]]) = true) := by decide +kernel

theorem checked800 : fastSearch 7 10 [5, 1, 3, 0, 6, 2, 7, 4] = out800 :=
  of_decide_eq_true checkedBatch800.1

theorem next801 : fastNext 7 [1, 5, 0, 3, 2, 6, 4, 7] = [[[1, 5], [0, 3], [2], [6], [4], [7]], [[1, 5], [0], [3], [2, 6], [4], [7]], [[1], [5], [0, 3], [2, 6], [4], [7]], [[1, 5], [0, 3], [2, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch800.2.1

theorem checked802 : fastSearch 7 11 [1, 0, 5, 3, 6, 4, 2, 7] = out802 :=
  of_decide_eq_true checkedBatch800.2.2.1

theorem checked803 : fastSearch 7 11 [1, 5, 0, 3, 7, 6, 4, 2] = out803 :=
  of_decide_eq_true checkedBatch800.2.2.2.1

theorem next804 : fastNext 7 [1, 0, 5, 3, 2, 4, 6, 7] = [[[1], [0, 5], [3], [2, 4], [6], [7]], [[1], [0, 5], [3], [2], [4, 6], [7]], [[1], [0], [5], [3], [2, 4, 6], [7]], [[1], [0, 5], [3], [2, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch800.2.2.2.2

def out805 : List Schedule := []

def out806 : List Schedule := []

def out807 : List Schedule := []

def out808 : List Schedule := []

private theorem checkedBatch805 :
    (decide (fastSearch 7 11 [2, 1, 3, 0, 5, 6, 4, 7] = out805) = true) ∧
    (decide (fastSearch 7 10 [5, 2, 1, 3, 0, 6, 4, 7] = out806) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 2, 3, 6, 0, 4, 7] = out807) = true) ∧
    (decide (fastSearch 7 10 [5, 2, 1, 3, 0, 6, 7, 4] = out808) = true) ∧
    (decide (fastNext 7 [1, 2, 5, 3, 0, 6, 4, 7] = [[[1, 2, 5], [3], [0], [6], [4], [7]],
      [[1, 2], [5], [3], [0, 6], [4], [7]],
      [[1], [2, 5], [3], [0, 6], [4], [7]],
      [[1, 2, 5], [3], [0], [6], [4, 7]]]) = true) := by decide +kernel

theorem checked805 : fastSearch 7 11 [2, 1, 3, 0, 5, 6, 4, 7] = out805 :=
  of_decide_eq_true checkedBatch805.1

theorem checked806 : fastSearch 7 10 [5, 2, 1, 3, 0, 6, 4, 7] = out806 :=
  of_decide_eq_true checkedBatch805.2.1

theorem checked807 : fastSearch 7 10 [1, 5, 2, 3, 6, 0, 4, 7] = out807 :=
  of_decide_eq_true checkedBatch805.2.2.1

theorem checked808 : fastSearch 7 10 [5, 2, 1, 3, 0, 6, 7, 4] = out808 :=
  of_decide_eq_true checkedBatch805.2.2.2.1

theorem next809 : fastNext 7 [1, 2, 5, 3, 0, 6, 4, 7] = [[[1, 2, 5], [3], [0], [6], [4], [7]], [[1, 2], [5], [3], [0, 6], [4], [7]], [[1], [2, 5], [3], [0, 6], [4], [7]], [[1, 2, 5], [3], [0], [6], [4, 7]]] :=
  of_decide_eq_true checkedBatch805.2.2.2.2

def out810 : List Schedule := []

def out811 : List Schedule := []

def out812 : List Schedule := []

def out813 : List Schedule := []

private theorem checkedBatch810 :
    (decide (fastSearch 7 11 [2, 1, 0, 3, 6, 5, 4, 7] = out810) = true) ∧
    (decide (fastSearch 7 10 [3, 2, 1, 0, 6, 5, 4, 7] = out811) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 3, 6, 0, 5, 4, 7] = out812) = true) ∧
    (decide (fastSearch 7 10 [3, 2, 1, 0, 6, 5, 7, 4] = out813) = true) ∧
    (decide (fastNext 7 [1, 2, 3, 0, 6, 5, 4, 7] = [[[1, 2, 3], [0], [6], [5], [4], [7]],
      [[1, 2], [3], [0, 6], [5], [4], [7]],
      [[1], [2, 3], [0, 6], [5], [4], [7]],
      [[1, 2, 3], [0], [6], [5], [4, 7]]]) = true) := by decide +kernel

theorem checked810 : fastSearch 7 11 [2, 1, 0, 3, 6, 5, 4, 7] = out810 :=
  of_decide_eq_true checkedBatch810.1

theorem checked811 : fastSearch 7 10 [3, 2, 1, 0, 6, 5, 4, 7] = out811 :=
  of_decide_eq_true checkedBatch810.2.1

theorem checked812 : fastSearch 7 10 [2, 1, 3, 6, 0, 5, 4, 7] = out812 :=
  of_decide_eq_true checkedBatch810.2.2.1

theorem checked813 : fastSearch 7 10 [3, 2, 1, 0, 6, 5, 7, 4] = out813 :=
  of_decide_eq_true checkedBatch810.2.2.2.1

theorem next814 : fastNext 7 [1, 2, 3, 0, 6, 5, 4, 7] = [[[1, 2, 3], [0], [6], [5], [4], [7]], [[1, 2], [3], [0, 6], [5], [4], [7]], [[1], [2, 3], [0, 6], [5], [4], [7]], [[1, 2, 3], [0], [6], [5], [4, 7]]] :=
  of_decide_eq_true checkedBatch810.2.2.2.2

def out815 : List Schedule := []

def out816 : List Schedule := []

def out817 : List Schedule := []

def out818 : List Schedule := []

def out819 : List Schedule := []

private theorem checkedBatch815 :
    (decide (fastSearch 7 11 [1, 2, 0, 6, 5, 3, 4, 7] = out815) = true) ∧
    (decide (fastSearch 7 11 [1, 2, 5, 3, 0, 6, 7, 4] = out816) = true) ∧
    (decide (fastSearch 7 11 [2, 1, 3, 0, 6, 5, 7, 4] = out817) = true) ∧
    (decide (fastSearch 7 11 [1, 2, 0, 6, 5, 3, 7, 4] = out818) = true) ∧
    (decide (fastSearch 7 11 [1, 2, 6, 5, 3, 0, 7, 4] = out819) = true) := by decide +kernel

theorem checked815 : fastSearch 7 11 [1, 2, 0, 6, 5, 3, 4, 7] = out815 :=
  of_decide_eq_true checkedBatch815.1

theorem checked816 : fastSearch 7 11 [1, 2, 5, 3, 0, 6, 7, 4] = out816 :=
  of_decide_eq_true checkedBatch815.2.1

theorem checked817 : fastSearch 7 11 [2, 1, 3, 0, 6, 5, 7, 4] = out817 :=
  of_decide_eq_true checkedBatch815.2.2.1

theorem checked818 : fastSearch 7 11 [1, 2, 0, 6, 5, 3, 7, 4] = out818 :=
  of_decide_eq_true checkedBatch815.2.2.2.1

theorem checked819 : fastSearch 7 11 [1, 2, 6, 5, 3, 0, 7, 4] = out819 :=
  of_decide_eq_true checkedBatch815.2.2.2.2

end MarkedDeterminantCoverage7
