/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction44
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction44.checked880
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out880 : List Schedule := []

def out881 : List Schedule := []

def out882 : List Schedule := []

def out883 : List Schedule := []

def out884 : List Schedule := []

private theorem checkedBatch880 :
    (decide (fastSearch 7 9 [5, 3, 2, 0, 1, 6, 4, 7] = out880) = true) ∧
    (decide (fastSearch 7 9 [3, 2, 5, 1, 0, 6, 4, 7] = out881) = true) ∧
    (decide (fastSearch 7 9 [2, 5, 3, 1, 0, 6, 4, 7] = out882) = true) ∧
    (decide (fastSearch 7 9 [3, 2, 5, 0, 6, 1, 4, 7] = out883) = true) ∧
    (decide (fastSearch 7 9 [2, 5, 3, 0, 6, 1, 4, 7] = out884) = true) := by decide +kernel

theorem checked880 : fastSearch 7 9 [5, 3, 2, 0, 1, 6, 4, 7] = out880 :=
  of_decide_eq_true checkedBatch880.1

theorem checked881 : fastSearch 7 9 [3, 2, 5, 1, 0, 6, 4, 7] = out881 :=
  of_decide_eq_true checkedBatch880.2.1

theorem checked882 : fastSearch 7 9 [2, 5, 3, 1, 0, 6, 4, 7] = out882 :=
  of_decide_eq_true checkedBatch880.2.2.1

theorem checked883 : fastSearch 7 9 [3, 2, 5, 0, 6, 1, 4, 7] = out883 :=
  of_decide_eq_true checkedBatch880.2.2.2.1

theorem checked884 : fastSearch 7 9 [2, 5, 3, 0, 6, 1, 4, 7] = out884 :=
  of_decide_eq_true checkedBatch880.2.2.2.2

def out885 : List Schedule := []

def out886 : List Schedule := []

def out887 : List Schedule := []

def out888 : List Schedule := []

def out889 : List Schedule := []

private theorem checkedBatch885 :
    (decide (fastSearch 7 9 [2, 3, 5, 6, 1, 0, 4, 7] = out885) = true) ∧
    (decide (fastSearch 7 9 [5, 3, 2, 6, 1, 0, 4, 7] = out886) = true) ∧
    (decide (fastSearch 7 9 [5, 3, 2, 0, 1, 6, 7, 4] = out887) = true) ∧
    (decide (fastSearch 7 9 [2, 3, 5, 6, 1, 0, 7, 4] = out888) = true) ∧
    (decide (fastSearch 7 9 [5, 3, 2, 6, 1, 0, 7, 4] = out889) = true) := by decide +kernel

theorem checked885 : fastSearch 7 9 [2, 3, 5, 6, 1, 0, 4, 7] = out885 :=
  of_decide_eq_true checkedBatch885.1

theorem checked886 : fastSearch 7 9 [5, 3, 2, 6, 1, 0, 4, 7] = out886 :=
  of_decide_eq_true checkedBatch885.2.1

theorem checked887 : fastSearch 7 9 [5, 3, 2, 0, 1, 6, 7, 4] = out887 :=
  of_decide_eq_true checkedBatch885.2.2.1

theorem checked888 : fastSearch 7 9 [2, 3, 5, 6, 1, 0, 7, 4] = out888 :=
  of_decide_eq_true checkedBatch885.2.2.2.1

theorem checked889 : fastSearch 7 9 [5, 3, 2, 6, 1, 0, 7, 4] = out889 :=
  of_decide_eq_true checkedBatch885.2.2.2.2

def out891 : List Schedule := []

def out892 : List Schedule := []

def out893 : List Schedule := []

def out894 : List Schedule := []

private theorem checkedBatch890 :
    (decide (fastNext 7 [2, 3, 5, 0, 1, 6, 4, 7] = [[[2, 3, 5], [0], [1], [6], [4], [7]],
      [[2, 3], [5], [0, 1], [6], [4], [7]],
      [[2], [3, 5], [0, 1], [6], [4], [7]],
      [[2, 3], [5], [0], [1, 6], [4], [7]],
      [[2], [3, 5], [0], [1, 6], [4], [7]],
      [[2], [3], [5], [0, 1, 6], [4], [7]],
      [[2, 3, 5], [0, 1, 6], [4], [7]],
      [[2, 3, 5], [0], [1], [6], [4, 7]],
      [[2], [3], [5], [0, 1, 6], [4, 7]],
      [[2, 3, 5], [0, 1, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [2, 3, 0, 5, 6, 4, 1, 7] = out891) = true) ∧
    (decide (fastSearch 7 10 [3, 2, 5, 0, 6, 4, 1, 7] = out892) = true) ∧
    (decide (fastSearch 7 10 [3, 2, 5, 0, 4, 1, 7, 6] = out893) = true) ∧
    (decide (fastSearch 7 10 [3, 2, 5, 0, 1, 7, 6, 4] = out894) = true) := by decide +kernel

theorem next890 : fastNext 7 [2, 3, 5, 0, 1, 6, 4, 7] = [[[2, 3, 5], [0], [1], [6], [4], [7]], [[2, 3], [5], [0, 1], [6], [4], [7]], [[2], [3, 5], [0, 1], [6], [4], [7]], [[2, 3], [5], [0], [1, 6], [4], [7]], [[2], [3, 5], [0], [1, 6], [4], [7]], [[2], [3], [5], [0, 1, 6], [4], [7]], [[2, 3, 5], [0, 1, 6], [4], [7]], [[2, 3, 5], [0], [1], [6], [4, 7]], [[2], [3], [5], [0, 1, 6], [4, 7]], [[2, 3, 5], [0, 1, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch890.1

theorem checked891 : fastSearch 7 10 [2, 3, 0, 5, 6, 4, 1, 7] = out891 :=
  of_decide_eq_true checkedBatch890.2.1

theorem checked892 : fastSearch 7 10 [3, 2, 5, 0, 6, 4, 1, 7] = out892 :=
  of_decide_eq_true checkedBatch890.2.2.1

theorem checked893 : fastSearch 7 10 [3, 2, 5, 0, 4, 1, 7, 6] = out893 :=
  of_decide_eq_true checkedBatch890.2.2.2.1

theorem checked894 : fastSearch 7 10 [3, 2, 5, 0, 1, 7, 6, 4] = out894 :=
  of_decide_eq_true checkedBatch890.2.2.2.2

def out895 : List Schedule := []

def out896 : List Schedule := []

def out897 : List Schedule := []

def out899 : List Schedule := []

private theorem checkedBatch895 :
    (decide (fastSearch 7 10 [3, 2, 0, 5, 7, 6, 4, 1] = out895) = true) ∧
    (decide (fastSearch 7 10 [2, 3, 5, 0, 7, 6, 4, 1] = out896) = true) ∧
    (decide (fastSearch 7 10 [3, 2, 5, 0, 7, 6, 4, 1] = out897) = true) ∧
    (decide (fastNext 7 [2, 3, 0, 5, 1, 4, 6, 7] = [[[2, 3], [0, 5], [1], [4], [6], [7]],
      [[2, 3], [0], [5], [1, 4], [6], [7]],
      [[2], [3], [0, 5], [1, 4], [6], [7]],
      [[2, 3], [0], [5], [1], [4, 6], [7]],
      [[2], [3], [0, 5], [1], [4, 6], [7]],
      [[2], [3], [0], [5], [1, 4, 6], [7]],
      [[2, 3], [0, 5], [1, 4, 6], [7]],
      [[2, 3], [0, 5], [1, 4], [6, 7]],
      [[2, 3], [0, 5], [1], [4, 6, 7]],
      [[2, 3], [0], [5], [1, 4, 6, 7]],
      [[2], [3], [0, 5], [1, 4, 6, 7]],
      [[2, 3], [0, 5], [1, 4, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [3, 2, 1, 0, 5, 6, 4, 7] = out899) = true) := by decide +kernel

theorem checked895 : fastSearch 7 10 [3, 2, 0, 5, 7, 6, 4, 1] = out895 :=
  of_decide_eq_true checkedBatch895.1

theorem checked896 : fastSearch 7 10 [2, 3, 5, 0, 7, 6, 4, 1] = out896 :=
  of_decide_eq_true checkedBatch895.2.1

theorem checked897 : fastSearch 7 10 [3, 2, 5, 0, 7, 6, 4, 1] = out897 :=
  of_decide_eq_true checkedBatch895.2.2.1

theorem next898 : fastNext 7 [2, 3, 0, 5, 1, 4, 6, 7] = [[[2, 3], [0, 5], [1], [4], [6], [7]], [[2, 3], [0], [5], [1, 4], [6], [7]], [[2], [3], [0, 5], [1, 4], [6], [7]], [[2, 3], [0], [5], [1], [4, 6], [7]], [[2], [3], [0, 5], [1], [4, 6], [7]], [[2], [3], [0], [5], [1, 4, 6], [7]], [[2, 3], [0, 5], [1, 4, 6], [7]], [[2, 3], [0, 5], [1, 4], [6, 7]], [[2, 3], [0, 5], [1], [4, 6, 7]], [[2, 3], [0], [5], [1, 4, 6, 7]], [[2], [3], [0, 5], [1, 4, 6, 7]], [[2, 3], [0, 5], [1, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch895.2.2.2.1

theorem checked899 : fastSearch 7 10 [3, 2, 1, 0, 5, 6, 4, 7] = out899 :=
  of_decide_eq_true checkedBatch895.2.2.2.2

end MarkedDeterminantCoverage7
