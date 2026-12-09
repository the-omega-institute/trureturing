/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction40
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction40.next800
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out801 : List Schedule := []

def out802 : List Schedule := []

def out803 : List Schedule := []

def out804 : List Schedule := []

private theorem checkedBatch800 :
    (decide (fastNext 4 [0, 1, 3, 2, 4, 6, 5, 7] = [[[0, 1, 3], [2], [4], [6], [5], [7]],
      [[0, 1, 3], [2, 4], [6], [5], [7]],
      [[0, 1, 3], [2], [4, 6], [5], [7]],
      [[0], [1], [3], [2, 4, 6], [5], [7]],
      [[0, 1, 3], [2, 4, 6], [5], [7]],
      [[0, 1], [3], [2], [4], [6], [5, 7]],
      [[0], [1, 3], [2], [4], [6], [5, 7]],
      [[0, 1], [3], [2, 4, 6], [5, 7]],
      [[0], [1, 3], [2, 4, 6], [5, 7]],
      [[0, 1, 3], [2, 4, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 4 13 [1, 0, 4, 3, 2, 6, 5, 7] = out801) = true) ∧
    (decide (fastSearch 4 13 [0, 4, 3, 2, 1, 6, 5, 7] = out802) = true) ∧
    (decide (fastSearch 4 13 [4, 3, 2, 1, 0, 6, 5, 7] = out803) = true) ∧
    (decide (fastSearch 4 13 [2, 1, 0, 3, 6, 5, 4, 7] = out804) = true) := by decide +kernel

theorem next800 : fastNext 4 [0, 1, 3, 2, 4, 6, 5, 7] = [[[0, 1, 3], [2], [4], [6], [5], [7]], [[0, 1, 3], [2, 4], [6], [5], [7]], [[0, 1, 3], [2], [4, 6], [5], [7]], [[0], [1], [3], [2, 4, 6], [5], [7]], [[0, 1, 3], [2, 4, 6], [5], [7]], [[0, 1], [3], [2], [4], [6], [5, 7]], [[0], [1, 3], [2], [4], [6], [5, 7]], [[0, 1], [3], [2, 4, 6], [5, 7]], [[0], [1, 3], [2, 4, 6], [5, 7]], [[0, 1, 3], [2, 4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch800.1

theorem checked801 : fastSearch 4 13 [1, 0, 4, 3, 2, 6, 5, 7] = out801 :=
  of_decide_eq_true checkedBatch800.2.1

theorem checked802 : fastSearch 4 13 [0, 4, 3, 2, 1, 6, 5, 7] = out802 :=
  of_decide_eq_true checkedBatch800.2.2.1

theorem checked803 : fastSearch 4 13 [4, 3, 2, 1, 0, 6, 5, 7] = out803 :=
  of_decide_eq_true checkedBatch800.2.2.2.1

theorem checked804 : fastSearch 4 13 [2, 1, 0, 3, 6, 5, 4, 7] = out804 :=
  of_decide_eq_true checkedBatch800.2.2.2.2

def out805 : List Schedule := []

def out806 : List Schedule := []

def out807 : List Schedule := []

def out808 : List Schedule := []

private theorem checkedBatch805 :
    (decide (fastSearch 4 11 [3, 1, 6, 0, 2, 5, 4, 7] = out805) = true) ∧
    (decide (fastSearch 4 11 [3, 1, 0, 6, 5, 2, 4, 7] = out806) = true) ∧
    (decide (fastSearch 4 11 [1, 3, 6, 0, 5, 2, 4, 7] = out807) = true) ∧
    (decide (fastSearch 4 11 [3, 1, 6, 0, 5, 2, 7, 4] = out808) = true) ∧
    (decide (fastNext 4 [1, 3, 0, 6, 2, 5, 4, 7] = [[[1, 3], [0, 6], [2], [5], [4], [7]],
      [[1, 3], [0], [6], [2, 5], [4], [7]],
      [[1], [3], [0, 6], [2, 5], [4], [7]],
      [[1, 3], [0, 6], [2, 5], [4, 7]]]) = true) := by decide +kernel

theorem checked805 : fastSearch 4 11 [3, 1, 6, 0, 2, 5, 4, 7] = out805 :=
  of_decide_eq_true checkedBatch805.1

theorem checked806 : fastSearch 4 11 [3, 1, 0, 6, 5, 2, 4, 7] = out806 :=
  of_decide_eq_true checkedBatch805.2.1

theorem checked807 : fastSearch 4 11 [1, 3, 6, 0, 5, 2, 4, 7] = out807 :=
  of_decide_eq_true checkedBatch805.2.2.1

theorem checked808 : fastSearch 4 11 [3, 1, 6, 0, 5, 2, 7, 4] = out808 :=
  of_decide_eq_true checkedBatch805.2.2.2.1

theorem next809 : fastNext 4 [1, 3, 0, 6, 2, 5, 4, 7] = [[[1, 3], [0, 6], [2], [5], [4], [7]], [[1, 3], [0], [6], [2, 5], [4], [7]], [[1], [3], [0, 6], [2, 5], [4], [7]], [[1, 3], [0, 6], [2, 5], [4, 7]]] :=
  of_decide_eq_true checkedBatch805.2.2.2.2

def out811 : List Schedule := []

def out812 : List Schedule := []

def out813 : List Schedule := []

def out814 : List Schedule := [[[[0, 2], [1, 6], [5], [4], [3], [7]], [[2], [0, 6], [1, 5], [4], [3], [7]], [[2], [6], [0, 5], [1], [4], [3, 7]], [[2], [6], [5], [0], [1, 4, 7], [3]], [[2, 6], [5], [0, 7], [4], [1], [3]], [[6], [2, 5, 7], [0, 4], [1], [3]], [[6], [7], [5], [2, 4], [0, 1, 3]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

private theorem checkedBatch810 :
    (decide (fastNext 4 [1, 0, 3, 2, 6, 5, 4, 7] = [[[1], [0, 3], [2, 6], [5], [4], [7]]]) = true) ∧
    (decide (fastSearch 4 13 [0, 3, 2, 1, 6, 5, 4, 7] = out811) = true) ∧
    (decide (fastSearch 4 13 [3, 2, 1, 0, 6, 5, 4, 7] = out812) = true) ∧
    (decide (fastSearch 4 13 [1, 0, 2, 6, 5, 4, 3, 7] = out813) = true) ∧
    (decide (fastSearch 4 13 [0, 2, 1, 6, 5, 4, 3, 7] = out814) = true) := by decide +kernel

theorem next810 : fastNext 4 [1, 0, 3, 2, 6, 5, 4, 7] = [[[1], [0, 3], [2, 6], [5], [4], [7]]] :=
  of_decide_eq_true checkedBatch810.1

theorem checked811 : fastSearch 4 13 [0, 3, 2, 1, 6, 5, 4, 7] = out811 :=
  of_decide_eq_true checkedBatch810.2.1

theorem checked812 : fastSearch 4 13 [3, 2, 1, 0, 6, 5, 4, 7] = out812 :=
  of_decide_eq_true checkedBatch810.2.2.1

theorem checked813 : fastSearch 4 13 [1, 0, 2, 6, 5, 4, 3, 7] = out813 :=
  of_decide_eq_true checkedBatch810.2.2.2.1

theorem checked814 : fastSearch 4 13 [0, 2, 1, 6, 5, 4, 3, 7] = out814 :=
  of_decide_eq_true checkedBatch810.2.2.2.2

def out815 : List Schedule := []

def out816 : List Schedule := []

def out817 : List Schedule := []

def out818 : List Schedule := []

def out819 : List Schedule := []

private theorem checkedBatch815 :
    (decide (fastSearch 4 13 [2, 1, 0, 6, 5, 4, 3, 7] = out815) = true) ∧
    (decide (fastSearch 4 13 [0, 1, 6, 5, 4, 3, 2, 7] = out816) = true) ∧
    (decide (fastSearch 4 13 [1, 0, 6, 5, 4, 3, 2, 7] = out817) = true) ∧
    (decide (fastSearch 4 13 [0, 6, 5, 4, 3, 2, 1, 7] = out818) = true) ∧
    (decide (fastSearch 4 13 [6, 5, 4, 3, 2, 1, 0, 7] = out819) = true) := by decide +kernel

theorem checked815 : fastSearch 4 13 [2, 1, 0, 6, 5, 4, 3, 7] = out815 :=
  of_decide_eq_true checkedBatch815.1

theorem checked816 : fastSearch 4 13 [0, 1, 6, 5, 4, 3, 2, 7] = out816 :=
  of_decide_eq_true checkedBatch815.2.1

theorem checked817 : fastSearch 4 13 [1, 0, 6, 5, 4, 3, 2, 7] = out817 :=
  of_decide_eq_true checkedBatch815.2.2.1

theorem checked818 : fastSearch 4 13 [0, 6, 5, 4, 3, 2, 1, 7] = out818 :=
  of_decide_eq_true checkedBatch815.2.2.2.1

theorem checked819 : fastSearch 4 13 [6, 5, 4, 3, 2, 1, 0, 7] = out819 :=
  of_decide_eq_true checkedBatch815.2.2.2.2

end MarkedDeterminantCoverage4
