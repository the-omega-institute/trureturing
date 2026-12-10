/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction44
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction44.next880
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out881 : List Schedule := []

def out882 : List Schedule := []

def out883 : List Schedule := []

def out884 : List Schedule := []

private theorem checkedBatch880 :
    (decide (fastNext 0 [0, 3, 4, 1, 2, 6, 7, 5] = [[[0], [3, 4], [1, 2], [6], [7], [5]],
      [[0], [3, 4], [1], [2, 6], [7], [5]],
      [[0], [3], [4], [1, 2, 6], [7], [5]],
      [[0, 3], [4], [1, 2, 6], [7], [5]],
      [[0, 3, 4], [1, 2, 6], [7], [5]],
      [[0], [3, 4], [1], [2], [6, 7], [5]],
      [[0], [3], [4], [1, 2], [6, 7], [5]],
      [[0, 3, 4], [1, 2], [6, 7], [5]],
      [[0], [3], [4], [1], [2, 6, 7], [5]],
      [[0, 3], [4], [1], [2, 6, 7], [5]],
      [[0, 3, 4], [1], [2, 6, 7], [5]],
      [[0, 3], [4], [1, 2, 6, 7], [5]],
      [[0, 3, 4], [1, 2, 6, 7], [5]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 6, 4, 1, 2, 7, 5] = out881) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 6, 4, 1, 2, 7, 5] = out882) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 3, 1, 7, 6, 2, 5] = out883) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 4, 7, 6, 1, 2, 5] = out884) = true) := by decide +kernel

theorem next880 : fastNext 0 [0, 3, 4, 1, 2, 6, 7, 5] = [[[0], [3, 4], [1, 2], [6], [7], [5]], [[0], [3, 4], [1], [2, 6], [7], [5]], [[0], [3], [4], [1, 2, 6], [7], [5]], [[0, 3], [4], [1, 2, 6], [7], [5]], [[0, 3, 4], [1, 2, 6], [7], [5]], [[0], [3, 4], [1], [2], [6, 7], [5]], [[0], [3], [4], [1, 2], [6, 7], [5]], [[0, 3, 4], [1, 2], [6, 7], [5]], [[0], [3], [4], [1], [2, 6, 7], [5]], [[0, 3], [4], [1], [2, 6, 7], [5]], [[0, 3, 4], [1], [2, 6, 7], [5]], [[0, 3], [4], [1, 2, 6, 7], [5]], [[0, 3, 4], [1, 2, 6, 7], [5]]] :=
  of_decide_eq_true checkedBatch880.1

theorem checked881 : fastSearch 0 10 [0, 3, 6, 4, 1, 2, 7, 5] = out881 :=
  of_decide_eq_true checkedBatch880.2.1

theorem checked882 : fastSearch 0 10 [3, 0, 6, 4, 1, 2, 7, 5] = out882 :=
  of_decide_eq_true checkedBatch880.2.2.1

theorem checked883 : fastSearch 0 9 [0, 4, 3, 1, 7, 6, 2, 5] = out883 :=
  of_decide_eq_true checkedBatch880.2.2.2.1

theorem checked884 : fastSearch 0 9 [0, 3, 4, 7, 6, 1, 2, 5] = out884 :=
  of_decide_eq_true checkedBatch880.2.2.2.2

def out885 : List Schedule := []

def out886 : List Schedule := []

def out887 : List Schedule := []

def out888 : List Schedule := []

def out889 : List Schedule := []

private theorem checkedBatch885 :
    (decide (fastSearch 0 9 [3, 0, 4, 7, 6, 1, 2, 5] = out885) = true) ∧
    (decide (fastSearch 0 9 [4, 3, 0, 7, 6, 1, 2, 5] = out886) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 3, 1, 6, 7, 5, 2] = out887) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 4, 6, 1, 7, 5, 2] = out888) = true) ∧
    (decide (fastSearch 0 9 [4, 3, 0, 6, 1, 7, 5, 2] = out889) = true) := by decide +kernel

theorem checked885 : fastSearch 0 9 [3, 0, 4, 7, 6, 1, 2, 5] = out885 :=
  of_decide_eq_true checkedBatch885.1

theorem checked886 : fastSearch 0 9 [4, 3, 0, 7, 6, 1, 2, 5] = out886 :=
  of_decide_eq_true checkedBatch885.2.1

theorem checked887 : fastSearch 0 9 [0, 4, 3, 1, 6, 7, 5, 2] = out887 :=
  of_decide_eq_true checkedBatch885.2.2.1

theorem checked888 : fastSearch 0 9 [0, 3, 4, 6, 1, 7, 5, 2] = out888 :=
  of_decide_eq_true checkedBatch885.2.2.2.1

theorem checked889 : fastSearch 0 9 [4, 3, 0, 6, 1, 7, 5, 2] = out889 :=
  of_decide_eq_true checkedBatch885.2.2.2.2

def out890 : List Schedule := []

def out891 : List Schedule := []

def out892 : List Schedule := []

def out893 : List Schedule := []

private theorem checkedBatch890 :
    (decide (fastSearch 0 9 [0, 3, 4, 1, 7, 6, 5, 2] = out890) = true) ∧
    (decide (fastSearch 0 9 [4, 3, 0, 1, 7, 6, 5, 2] = out891) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 3, 7, 6, 1, 5, 2] = out892) = true) ∧
    (decide (fastSearch 0 9 [4, 3, 0, 7, 6, 1, 5, 2] = out893) = true) ∧
    (decide (fastNext 0 [0, 3, 4, 1, 6, 7, 2, 5] = [[[0], [3, 4], [1, 6], [7], [2], [5]],
      [[0], [3, 4], [1], [6, 7], [2], [5]],
      [[0], [3], [4], [1, 6, 7], [2], [5]],
      [[0, 3], [4], [1, 6, 7], [2], [5]],
      [[0, 3, 4], [1, 6, 7], [2], [5]],
      [[0], [3, 4], [1], [6], [7], [2, 5]],
      [[0], [3], [4], [1, 6], [7], [2, 5]],
      [[0, 3, 4], [1, 6], [7], [2, 5]],
      [[0], [3], [4], [1], [6, 7], [2, 5]],
      [[0, 3, 4], [1], [6, 7], [2, 5]],
      [[0], [3, 4], [1, 6, 7], [2, 5]],
      [[0, 3, 4], [1, 6, 7], [2, 5]]]) = true) := by decide +kernel

theorem checked890 : fastSearch 0 9 [0, 3, 4, 1, 7, 6, 5, 2] = out890 :=
  of_decide_eq_true checkedBatch890.1

theorem checked891 : fastSearch 0 9 [4, 3, 0, 1, 7, 6, 5, 2] = out891 :=
  of_decide_eq_true checkedBatch890.2.1

theorem checked892 : fastSearch 0 9 [0, 4, 3, 7, 6, 1, 5, 2] = out892 :=
  of_decide_eq_true checkedBatch890.2.2.1

theorem checked893 : fastSearch 0 9 [4, 3, 0, 7, 6, 1, 5, 2] = out893 :=
  of_decide_eq_true checkedBatch890.2.2.2.1

theorem next894 : fastNext 0 [0, 3, 4, 1, 6, 7, 2, 5] = [[[0], [3, 4], [1, 6], [7], [2], [5]], [[0], [3, 4], [1], [6, 7], [2], [5]], [[0], [3], [4], [1, 6, 7], [2], [5]], [[0, 3], [4], [1, 6, 7], [2], [5]], [[0, 3, 4], [1, 6, 7], [2], [5]], [[0], [3, 4], [1], [6], [7], [2, 5]], [[0], [3], [4], [1, 6], [7], [2, 5]], [[0, 3, 4], [1, 6], [7], [2, 5]], [[0], [3], [4], [1], [6, 7], [2, 5]], [[0, 3, 4], [1], [6, 7], [2, 5]], [[0], [3, 4], [1, 6, 7], [2, 5]], [[0, 3, 4], [1, 6, 7], [2, 5]]] :=
  of_decide_eq_true checkedBatch890.2.2.2.2

def out895 : List Schedule := []

def out897 : List Schedule := []

def out899 : List Schedule := []

private theorem checkedBatch895 :
    (decide (fastSearch 0 10 [0, 3, 1, 6, 4, 7, 2, 5] = out895) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 4, 6, 2, 7, 5] = [[[0], [3], [1, 4, 6], [2], [7], [5]],
      [[0, 3], [1, 4, 6], [2], [7], [5]],
      [[0], [3], [1, 4], [6], [2, 7], [5]],
      [[0], [3], [1], [4, 6], [2, 7], [5]]]) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 4, 1, 6, 2, 7, 5] = out897) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 4, 2, 6, 5, 7] = [[[0], [3], [1, 4], [2, 6], [5], [7]],
      [[0], [3], [1, 4], [2], [6], [5, 7]],
      [[0], [3], [1], [4], [2, 6], [5, 7]],
      [[0, 3], [1, 4], [2, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 6, 2, 1, 4, 5, 7] = out899) = true) := by decide +kernel

theorem checked895 : fastSearch 0 10 [0, 3, 1, 6, 4, 7, 2, 5] = out895 :=
  of_decide_eq_true checkedBatch895.1

theorem next896 : fastNext 0 [0, 3, 1, 4, 6, 2, 7, 5] = [[[0], [3], [1, 4, 6], [2], [7], [5]], [[0, 3], [1, 4, 6], [2], [7], [5]], [[0], [3], [1, 4], [6], [2, 7], [5]], [[0], [3], [1], [4, 6], [2, 7], [5]]] :=
  of_decide_eq_true checkedBatch895.2.1

theorem checked897 : fastSearch 0 11 [3, 0, 4, 1, 6, 2, 7, 5] = out897 :=
  of_decide_eq_true checkedBatch895.2.2.1

theorem next898 : fastNext 0 [0, 3, 1, 4, 2, 6, 5, 7] = [[[0], [3], [1, 4], [2, 6], [5], [7]], [[0], [3], [1, 4], [2], [6], [5, 7]], [[0], [3], [1], [4], [2, 6], [5, 7]], [[0, 3], [1, 4], [2, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch895.2.2.2.1

theorem checked899 : fastSearch 0 11 [0, 3, 6, 2, 1, 4, 5, 7] = out899 :=
  of_decide_eq_true checkedBatch895.2.2.2.2

end MarkedDeterminantCoverage0
