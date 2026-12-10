/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction45
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction45.checked900
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out900 : List Schedule := []

def out901 : List Schedule := []

def out902 : List Schedule := []

def out903 : List Schedule := []

private theorem checkedBatch900 :
    (decide (fastSearch 0 11 [3, 0, 6, 2, 1, 4, 5, 7] = out900) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 6, 1, 5, 2, 4, 7] = out901) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 6, 1, 2, 5, 7, 4] = out902) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 6, 1, 5, 2, 7, 4] = out903) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 6, 2, 5, 4, 7] = [[[0], [3], [1, 6], [2, 5], [4], [7]],
      [[0], [3], [1, 6], [2], [5], [4, 7]],
      [[0], [3], [1], [6], [2, 5], [4, 7]],
      [[0, 3], [1, 6], [2, 5], [4, 7]]]) = true) := by decide +kernel

theorem checked900 : fastSearch 0 11 [3, 0, 6, 2, 1, 4, 5, 7] = out900 :=
  of_decide_eq_true checkedBatch900.1

theorem checked901 : fastSearch 0 10 [0, 3, 6, 1, 5, 2, 4, 7] = out901 :=
  of_decide_eq_true checkedBatch900.2.1

theorem checked902 : fastSearch 0 10 [0, 3, 6, 1, 2, 5, 7, 4] = out902 :=
  of_decide_eq_true checkedBatch900.2.2.1

theorem checked903 : fastSearch 0 10 [3, 0, 6, 1, 5, 2, 7, 4] = out903 :=
  of_decide_eq_true checkedBatch900.2.2.2.1

theorem next904 : fastNext 0 [0, 3, 1, 6, 2, 5, 4, 7] = [[[0], [3], [1, 6], [2, 5], [4], [7]], [[0], [3], [1, 6], [2], [5], [4, 7]], [[0], [3], [1], [6], [2, 5], [4, 7]], [[0, 3], [1, 6], [2, 5], [4, 7]]] :=
  of_decide_eq_true checkedBatch900.2.2.2.2

def out905 : List Schedule := []

def out906 : List Schedule := []

def out907 : List Schedule := []

def out908 : List Schedule := []

def out909 : List Schedule := []

private theorem checkedBatch905 :
    (decide (fastSearch 0 10 [0, 3, 6, 1, 4, 2, 7, 5] = out905) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 3, 2, 1, 7, 4, 5] = out906) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 3, 1, 7, 2, 4, 5] = out907) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 6, 7, 2, 1, 4, 5] = out908) = true) ∧
    (decide (fastSearch 0 9 [3, 0, 6, 7, 2, 1, 4, 5] = out909) = true) := by decide +kernel

theorem checked905 : fastSearch 0 10 [0, 3, 6, 1, 4, 2, 7, 5] = out905 :=
  of_decide_eq_true checkedBatch905.1

theorem checked906 : fastSearch 0 9 [0, 6, 3, 2, 1, 7, 4, 5] = out906 :=
  of_decide_eq_true checkedBatch905.2.1

theorem checked907 : fastSearch 0 9 [0, 6, 3, 1, 7, 2, 4, 5] = out907 :=
  of_decide_eq_true checkedBatch905.2.2.1

theorem checked908 : fastSearch 0 9 [0, 3, 6, 7, 2, 1, 4, 5] = out908 :=
  of_decide_eq_true checkedBatch905.2.2.2.1

theorem checked909 : fastSearch 0 9 [3, 0, 6, 7, 2, 1, 4, 5] = out909 :=
  of_decide_eq_true checkedBatch905.2.2.2.2

def out910 : List Schedule := []

def out911 : List Schedule := []

def out912 : List Schedule := []

def out913 : List Schedule := []

def out914 : List Schedule := []

private theorem checkedBatch910 :
    (decide (fastSearch 0 9 [6, 3, 0, 7, 2, 1, 4, 5] = out910) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 3, 1, 2, 7, 5, 4] = out911) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 6, 2, 1, 7, 5, 4] = out912) = true) ∧
    (decide (fastSearch 0 9 [6, 3, 0, 2, 1, 7, 5, 4] = out913) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 6, 1, 7, 2, 5, 4] = out914) = true) := by decide +kernel

theorem checked910 : fastSearch 0 9 [6, 3, 0, 7, 2, 1, 4, 5] = out910 :=
  of_decide_eq_true checkedBatch910.1

theorem checked911 : fastSearch 0 9 [0, 6, 3, 1, 2, 7, 5, 4] = out911 :=
  of_decide_eq_true checkedBatch910.2.1

theorem checked912 : fastSearch 0 9 [0, 3, 6, 2, 1, 7, 5, 4] = out912 :=
  of_decide_eq_true checkedBatch910.2.2.1

theorem checked913 : fastSearch 0 9 [6, 3, 0, 2, 1, 7, 5, 4] = out913 :=
  of_decide_eq_true checkedBatch910.2.2.2.1

theorem checked914 : fastSearch 0 9 [0, 3, 6, 1, 7, 2, 5, 4] = out914 :=
  of_decide_eq_true checkedBatch910.2.2.2.2

def out915 : List Schedule := []

def out916 : List Schedule := []

def out917 : List Schedule := []

def out919 : List Schedule := []

private theorem checkedBatch915 :
    (decide (fastSearch 0 9 [6, 3, 0, 1, 7, 2, 5, 4] = out915) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 3, 7, 2, 1, 5, 4] = out916) = true) ∧
    (decide (fastSearch 0 9 [6, 3, 0, 7, 2, 1, 5, 4] = out917) = true) ∧
    (decide (fastNext 0 [0, 3, 6, 1, 2, 7, 4, 5] = [[[0], [3, 6], [1, 2], [7], [4], [5]],
      [[0], [3, 6], [1], [2, 7], [4], [5]],
      [[0], [3], [6], [1, 2, 7], [4], [5]],
      [[0, 3], [6], [1, 2, 7], [4], [5]],
      [[0, 3, 6], [1, 2, 7], [4], [5]],
      [[0], [3, 6], [1], [2], [7], [4, 5]],
      [[0], [3], [6], [1, 2], [7], [4, 5]],
      [[0, 3, 6], [1, 2], [7], [4, 5]],
      [[0], [3], [6], [1], [2, 7], [4, 5]],
      [[0, 3, 6], [1], [2, 7], [4, 5]],
      [[0], [3, 6], [1, 2, 7], [4, 5]],
      [[0, 3, 6], [1, 2, 7], [4, 5]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 1, 6, 7, 4, 2, 5] = out919) = true) := by decide +kernel

theorem checked915 : fastSearch 0 9 [6, 3, 0, 1, 7, 2, 5, 4] = out915 :=
  of_decide_eq_true checkedBatch915.1

theorem checked916 : fastSearch 0 9 [0, 6, 3, 7, 2, 1, 5, 4] = out916 :=
  of_decide_eq_true checkedBatch915.2.1

theorem checked917 : fastSearch 0 9 [6, 3, 0, 7, 2, 1, 5, 4] = out917 :=
  of_decide_eq_true checkedBatch915.2.2.1

theorem next918 : fastNext 0 [0, 3, 6, 1, 2, 7, 4, 5] = [[[0], [3, 6], [1, 2], [7], [4], [5]], [[0], [3, 6], [1], [2, 7], [4], [5]], [[0], [3], [6], [1, 2, 7], [4], [5]], [[0, 3], [6], [1, 2, 7], [4], [5]], [[0, 3, 6], [1, 2, 7], [4], [5]], [[0], [3, 6], [1], [2], [7], [4, 5]], [[0], [3], [6], [1, 2], [7], [4, 5]], [[0, 3, 6], [1, 2], [7], [4, 5]], [[0], [3], [6], [1], [2, 7], [4, 5]], [[0, 3, 6], [1], [2, 7], [4, 5]], [[0], [3, 6], [1, 2, 7], [4, 5]], [[0, 3, 6], [1, 2, 7], [4, 5]]] :=
  of_decide_eq_true checkedBatch915.2.2.2.1

theorem checked919 : fastSearch 0 10 [0, 3, 1, 6, 7, 4, 2, 5] = out919 :=
  of_decide_eq_true checkedBatch915.2.2.2.2

end MarkedDeterminantCoverage0
