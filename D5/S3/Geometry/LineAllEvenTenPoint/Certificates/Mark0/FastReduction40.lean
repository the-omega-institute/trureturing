/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction40
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction40.checked800
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out800 : List Schedule := []

def out801 : List Schedule := []

def out802 : List Schedule := []

def out803 : List Schedule := []

def out804 : List Schedule := []

private theorem checkedBatch800 :
    (decide (fastSearch 0 10 [0, 3, 2, 1, 7, 6, 4, 5] = out800) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 3, 7, 6, 1, 4, 5] = out801) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 3, 7, 6, 1, 4, 5] = out802) = true) ∧
    (decide (fastSearch 0 10 [3, 2, 0, 7, 6, 1, 4, 5] = out803) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 1, 6, 7, 5, 4] = out804) = true) := by decide +kernel

theorem checked800 : fastSearch 0 10 [0, 3, 2, 1, 7, 6, 4, 5] = out800 :=
  of_decide_eq_true checkedBatch800.1

theorem checked801 : fastSearch 0 10 [0, 2, 3, 7, 6, 1, 4, 5] = out801 :=
  of_decide_eq_true checkedBatch800.2.1

theorem checked802 : fastSearch 0 10 [2, 0, 3, 7, 6, 1, 4, 5] = out802 :=
  of_decide_eq_true checkedBatch800.2.2.1

theorem checked803 : fastSearch 0 10 [3, 2, 0, 7, 6, 1, 4, 5] = out803 :=
  of_decide_eq_true checkedBatch800.2.2.2.1

theorem checked804 : fastSearch 0 10 [0, 3, 2, 1, 6, 7, 5, 4] = out804 :=
  of_decide_eq_true checkedBatch800.2.2.2.2

def out805 : List Schedule := []

def out806 : List Schedule := []

def out807 : List Schedule := []

def out808 : List Schedule := []

def out809 : List Schedule := []

private theorem checkedBatch805 :
    (decide (fastSearch 0 10 [0, 2, 3, 6, 1, 7, 5, 4] = out805) = true) ∧
    (decide (fastSearch 0 10 [3, 2, 0, 6, 1, 7, 5, 4] = out806) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 3, 1, 7, 6, 5, 4] = out807) = true) ∧
    (decide (fastSearch 0 10 [3, 2, 0, 1, 7, 6, 5, 4] = out808) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 7, 6, 1, 5, 4] = out809) = true) := by decide +kernel

theorem checked805 : fastSearch 0 10 [0, 2, 3, 6, 1, 7, 5, 4] = out805 :=
  of_decide_eq_true checkedBatch805.1

theorem checked806 : fastSearch 0 10 [3, 2, 0, 6, 1, 7, 5, 4] = out806 :=
  of_decide_eq_true checkedBatch805.2.1

theorem checked807 : fastSearch 0 10 [0, 2, 3, 1, 7, 6, 5, 4] = out807 :=
  of_decide_eq_true checkedBatch805.2.2.1

theorem checked808 : fastSearch 0 10 [3, 2, 0, 1, 7, 6, 5, 4] = out808 :=
  of_decide_eq_true checkedBatch805.2.2.2.1

theorem checked809 : fastSearch 0 10 [0, 3, 2, 7, 6, 1, 5, 4] = out809 :=
  of_decide_eq_true checkedBatch805.2.2.2.2

def out810 : List Schedule := []

def out812 : List Schedule := []

def out813 : List Schedule := []

def out814 : List Schedule := []

private theorem checkedBatch810 :
    (decide (fastSearch 0 10 [3, 2, 0, 7, 6, 1, 5, 4] = out810) = true) ∧
    (decide (fastNext 0 [0, 2, 3, 1, 6, 7, 4, 5] = [[[0], [2, 3], [1, 6], [7], [4], [5]],
      [[0], [2, 3], [1], [6, 7], [4], [5]],
      [[0], [2], [3], [1, 6, 7], [4], [5]],
      [[0, 2], [3], [1, 6, 7], [4], [5]],
      [[0, 2, 3], [1, 6, 7], [4], [5]],
      [[0], [2, 3], [1], [6], [7], [4, 5]],
      [[0], [2], [3], [1, 6], [7], [4, 5]],
      [[0, 2, 3], [1, 6], [7], [4, 5]],
      [[0], [2], [3], [1], [6, 7], [4, 5]],
      [[0, 2, 3], [1], [6, 7], [4, 5]],
      [[0], [2, 3], [1, 6, 7], [4, 5]],
      [[0, 2, 3], [1, 6, 7], [4, 5]]]) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 2, 7, 1, 3, 4, 5] = out812) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 2, 1, 7, 4, 3, 5] = out813) = true) ∧
    (decide (fastSearch 0 9 [0, 2, 6, 7, 1, 4, 3, 5] = out814) = true) := by decide +kernel

theorem checked810 : fastSearch 0 10 [3, 2, 0, 7, 6, 1, 5, 4] = out810 :=
  of_decide_eq_true checkedBatch810.1

theorem next811 : fastNext 0 [0, 2, 3, 1, 6, 7, 4, 5] = [[[0], [2, 3], [1, 6], [7], [4], [5]], [[0], [2, 3], [1], [6, 7], [4], [5]], [[0], [2], [3], [1, 6, 7], [4], [5]], [[0, 2], [3], [1, 6, 7], [4], [5]], [[0, 2, 3], [1, 6, 7], [4], [5]], [[0], [2, 3], [1], [6], [7], [4, 5]], [[0], [2], [3], [1, 6], [7], [4, 5]], [[0, 2, 3], [1, 6], [7], [4, 5]], [[0], [2], [3], [1], [6, 7], [4, 5]], [[0, 2, 3], [1], [6, 7], [4, 5]], [[0], [2, 3], [1, 6, 7], [4, 5]], [[0, 2, 3], [1, 6, 7], [4, 5]]] :=
  of_decide_eq_true checkedBatch810.2.1

theorem checked812 : fastSearch 0 9 [0, 6, 2, 7, 1, 3, 4, 5] = out812 :=
  of_decide_eq_true checkedBatch810.2.2.1

theorem checked813 : fastSearch 0 9 [0, 6, 2, 1, 7, 4, 3, 5] = out813 :=
  of_decide_eq_true checkedBatch810.2.2.2.1

theorem checked814 : fastSearch 0 9 [0, 2, 6, 7, 1, 4, 3, 5] = out814 :=
  of_decide_eq_true checkedBatch810.2.2.2.2

def out815 : List Schedule := []

def out816 : List Schedule := []

def out817 : List Schedule := []

def out818 : List Schedule := []

def out819 : List Schedule := []

private theorem checkedBatch815 :
    (decide (fastSearch 0 9 [6, 2, 0, 7, 1, 4, 3, 5] = out815) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 2, 1, 7, 3, 5, 4] = out816) = true) ∧
    (decide (fastSearch 0 9 [0, 2, 6, 7, 1, 3, 5, 4] = out817) = true) ∧
    (decide (fastSearch 0 9 [6, 2, 0, 7, 1, 3, 5, 4] = out818) = true) ∧
    (decide (fastSearch 0 9 [0, 2, 6, 1, 7, 5, 4, 3] = out819) = true) := by decide +kernel

theorem checked815 : fastSearch 0 9 [6, 2, 0, 7, 1, 4, 3, 5] = out815 :=
  of_decide_eq_true checkedBatch815.1

theorem checked816 : fastSearch 0 9 [0, 6, 2, 1, 7, 3, 5, 4] = out816 :=
  of_decide_eq_true checkedBatch815.2.1

theorem checked817 : fastSearch 0 9 [0, 2, 6, 7, 1, 3, 5, 4] = out817 :=
  of_decide_eq_true checkedBatch815.2.2.1

theorem checked818 : fastSearch 0 9 [6, 2, 0, 7, 1, 3, 5, 4] = out818 :=
  of_decide_eq_true checkedBatch815.2.2.2.1

theorem checked819 : fastSearch 0 9 [0, 2, 6, 1, 7, 5, 4, 3] = out819 :=
  of_decide_eq_true checkedBatch815.2.2.2.2

end MarkedDeterminantCoverage0
