/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction45
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction45.checked900
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out900 : List Schedule := []

def out901 : List Schedule := []

def out902 : List Schedule := []

def out903 : List Schedule := []

def out904 : List Schedule := []

private theorem checkedBatch900 :
    (decide (fastSearch 7 10 [3, 2, 0, 1, 6, 5, 4, 7] = out900) = true) ∧
    (decide (fastSearch 7 10 [2, 3, 1, 0, 6, 5, 4, 7] = out901) = true) ∧
    (decide (fastSearch 7 10 [2, 3, 0, 6, 5, 1, 4, 7] = out902) = true) ∧
    (decide (fastSearch 7 10 [2, 3, 5, 1, 0, 6, 7, 4] = out903) = true) ∧
    (decide (fastSearch 7 10 [2, 3, 0, 6, 5, 1, 7, 4] = out904) = true) := by decide +kernel

theorem checked900 : fastSearch 7 10 [3, 2, 0, 1, 6, 5, 4, 7] = out900 :=
  of_decide_eq_true checkedBatch900.1

theorem checked901 : fastSearch 7 10 [2, 3, 1, 0, 6, 5, 4, 7] = out901 :=
  of_decide_eq_true checkedBatch900.2.1

theorem checked902 : fastSearch 7 10 [2, 3, 0, 6, 5, 1, 4, 7] = out902 :=
  of_decide_eq_true checkedBatch900.2.2.1

theorem checked903 : fastSearch 7 10 [2, 3, 5, 1, 0, 6, 7, 4] = out903 :=
  of_decide_eq_true checkedBatch900.2.2.2.1

theorem checked904 : fastSearch 7 10 [2, 3, 0, 6, 5, 1, 7, 4] = out904 :=
  of_decide_eq_true checkedBatch900.2.2.2.2

def out905 : List Schedule := []

def out906 : List Schedule := []

def out908 : List Schedule := []

def out909 : List Schedule := []

private theorem checkedBatch905 :
    (decide (fastSearch 7 10 [2, 3, 6, 5, 1, 0, 7, 4] = out905) = true) ∧
    (decide (fastSearch 7 10 [3, 2, 6, 5, 1, 0, 7, 4] = out906) = true) ∧
    (decide (fastNext 7 [2, 3, 0, 1, 5, 6, 4, 7] = [[[2, 3], [0, 1], [5], [6], [4], [7]],
      [[2, 3], [0], [1, 5], [6], [4], [7]],
      [[2], [3], [0, 1, 5], [6], [4], [7]],
      [[2, 3], [0], [1], [5, 6], [4], [7]],
      [[2], [3], [0, 1], [5, 6], [4], [7]],
      [[2], [3], [0], [1, 5, 6], [4], [7]],
      [[2], [3], [0, 1, 5], [6], [4, 7]],
      [[2, 3], [0, 1], [5, 6], [4, 7]],
      [[2], [3], [0], [1, 5, 6], [4, 7]],
      [[2], [3], [0, 1, 5, 6], [4, 7]],
      [[2, 3], [0, 1, 5, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [2, 5, 3, 0, 1, 6, 4, 7] = out908) = true) ∧
    (decide (fastSearch 7 9 [3, 2, 0, 6, 5, 1, 4, 7] = out909) = true) := by decide +kernel

theorem checked905 : fastSearch 7 10 [2, 3, 6, 5, 1, 0, 7, 4] = out905 :=
  of_decide_eq_true checkedBatch905.1

theorem checked906 : fastSearch 7 10 [3, 2, 6, 5, 1, 0, 7, 4] = out906 :=
  of_decide_eq_true checkedBatch905.2.1

theorem next907 : fastNext 7 [2, 3, 0, 1, 5, 6, 4, 7] = [[[2, 3], [0, 1], [5], [6], [4], [7]], [[2, 3], [0], [1, 5], [6], [4], [7]], [[2], [3], [0, 1, 5], [6], [4], [7]], [[2, 3], [0], [1], [5, 6], [4], [7]], [[2], [3], [0, 1], [5, 6], [4], [7]], [[2], [3], [0], [1, 5, 6], [4], [7]], [[2], [3], [0, 1, 5], [6], [4, 7]], [[2, 3], [0, 1], [5, 6], [4, 7]], [[2], [3], [0], [1, 5, 6], [4, 7]], [[2], [3], [0, 1, 5, 6], [4, 7]], [[2, 3], [0, 1, 5, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch905.2.2.1

theorem checked908 : fastSearch 7 10 [2, 5, 3, 0, 1, 6, 4, 7] = out908 :=
  of_decide_eq_true checkedBatch905.2.2.2.1

theorem checked909 : fastSearch 7 9 [3, 2, 0, 6, 5, 1, 4, 7] = out909 :=
  of_decide_eq_true checkedBatch905.2.2.2.2

def out910 : List Schedule := []

def out911 : List Schedule := []

def out912 : List Schedule := []

def out913 : List Schedule := []

def out914 : List Schedule := []

private theorem checkedBatch910 :
    (decide (fastSearch 7 9 [2, 3, 6, 5, 0, 1, 4, 7] = out910) = true) ∧
    (decide (fastSearch 7 9 [3, 2, 0, 5, 6, 4, 1, 7] = out911) = true) ∧
    (decide (fastSearch 7 9 [2, 3, 5, 0, 6, 4, 1, 7] = out912) = true) ∧
    (decide (fastSearch 7 9 [2, 3, 0, 6, 5, 4, 1, 7] = out913) = true) ∧
    (decide (fastSearch 7 9 [3, 2, 6, 5, 0, 4, 1, 7] = out914) = true) := by decide +kernel

theorem checked910 : fastSearch 7 9 [2, 3, 6, 5, 0, 1, 4, 7] = out910 :=
  of_decide_eq_true checkedBatch910.1

theorem checked911 : fastSearch 7 9 [3, 2, 0, 5, 6, 4, 1, 7] = out911 :=
  of_decide_eq_true checkedBatch910.2.1

theorem checked912 : fastSearch 7 9 [2, 3, 5, 0, 6, 4, 1, 7] = out912 :=
  of_decide_eq_true checkedBatch910.2.2.1

theorem checked913 : fastSearch 7 9 [2, 3, 0, 6, 5, 4, 1, 7] = out913 :=
  of_decide_eq_true checkedBatch910.2.2.2.1

theorem checked914 : fastSearch 7 9 [3, 2, 6, 5, 0, 4, 1, 7] = out914 :=
  of_decide_eq_true checkedBatch910.2.2.2.2

def out915 : List Schedule := []

def out916 : List Schedule := []

def out917 : List Schedule := []

def out918 : List Schedule := []

def out919 : List Schedule := []

private theorem checkedBatch915 :
    (decide (fastSearch 7 9 [2, 3, 6, 5, 0, 1, 7, 4] = out915) = true) ∧
    (decide (fastSearch 7 9 [3, 2, 5, 0, 6, 7, 4, 1] = out916) = true) ∧
    (decide (fastSearch 7 9 [3, 2, 0, 6, 5, 7, 4, 1] = out917) = true) ∧
    (decide (fastSearch 7 9 [2, 3, 6, 5, 0, 7, 4, 1] = out918) = true) ∧
    (decide (fastSearch 7 9 [3, 2, 6, 5, 0, 7, 4, 1] = out919) = true) := by decide +kernel

theorem checked915 : fastSearch 7 9 [2, 3, 6, 5, 0, 1, 7, 4] = out915 :=
  of_decide_eq_true checkedBatch915.1

theorem checked916 : fastSearch 7 9 [3, 2, 5, 0, 6, 7, 4, 1] = out916 :=
  of_decide_eq_true checkedBatch915.2.1

theorem checked917 : fastSearch 7 9 [3, 2, 0, 6, 5, 7, 4, 1] = out917 :=
  of_decide_eq_true checkedBatch915.2.2.1

theorem checked918 : fastSearch 7 9 [2, 3, 6, 5, 0, 7, 4, 1] = out918 :=
  of_decide_eq_true checkedBatch915.2.2.2.1

theorem checked919 : fastSearch 7 9 [3, 2, 6, 5, 0, 7, 4, 1] = out919 :=
  of_decide_eq_true checkedBatch915.2.2.2.2

end MarkedDeterminantCoverage7
