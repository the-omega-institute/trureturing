/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction50
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction50.next1000
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1001 : List Schedule := []

def out1002 : List Schedule := []

def out1003 : List Schedule := []

def out1004 : List Schedule := []

private theorem checkedBatch1000 :
    (decide (fastNext 0 [0, 1, 6, 3, 7, 2, 4, 5] = [[[0], [1, 6], [3, 7], [2], [4], [5]],
      [[0], [1, 6], [3], [7], [2, 4], [5]],
      [[0], [1], [6], [3, 7], [2, 4], [5]],
      [[0, 1, 6], [3, 7], [2, 4], [5]],
      [[0], [1, 6], [3], [7], [2], [4, 5]],
      [[0], [1], [6], [3, 7], [2], [4, 5]],
      [[0, 1, 6], [3, 7], [2], [4, 5]],
      [[0], [1], [6], [3], [7], [2, 4, 5]],
      [[0, 1], [6], [3], [7], [2, 4, 5]],
      [[0, 1, 6], [3], [7], [2, 4, 5]],
      [[0], [1, 6], [3, 7], [2, 4, 5]],
      [[0, 1, 6], [3, 7], [2, 4, 5]]]) = true) ∧
    (decide (fastSearch 0 10 [6, 3, 1, 0, 7, 2, 4, 5] = out1001) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 6, 3, 2, 7, 5, 4] = out1002) = true) ∧
    (decide (fastSearch 0 10 [6, 3, 1, 0, 2, 7, 5, 4] = out1003) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 3, 6, 7, 2, 5, 4] = out1004) = true) := by decide +kernel

theorem next1000 : fastNext 0 [0, 1, 6, 3, 7, 2, 4, 5] = [[[0], [1, 6], [3, 7], [2], [4], [5]], [[0], [1, 6], [3], [7], [2, 4], [5]], [[0], [1], [6], [3, 7], [2, 4], [5]], [[0, 1, 6], [3, 7], [2, 4], [5]], [[0], [1, 6], [3], [7], [2], [4, 5]], [[0], [1], [6], [3, 7], [2], [4, 5]], [[0, 1, 6], [3, 7], [2], [4, 5]], [[0], [1], [6], [3], [7], [2, 4, 5]], [[0, 1], [6], [3], [7], [2, 4, 5]], [[0, 1, 6], [3], [7], [2, 4, 5]], [[0], [1, 6], [3, 7], [2, 4, 5]], [[0, 1, 6], [3, 7], [2, 4, 5]]] :=
  of_decide_eq_true checkedBatch1000.1

theorem checked1001 : fastSearch 0 10 [6, 3, 1, 0, 7, 2, 4, 5] = out1001 :=
  of_decide_eq_true checkedBatch1000.2.1

theorem checked1002 : fastSearch 0 10 [0, 1, 6, 3, 2, 7, 5, 4] = out1002 :=
  of_decide_eq_true checkedBatch1000.2.2.1

theorem checked1003 : fastSearch 0 10 [6, 3, 1, 0, 2, 7, 5, 4] = out1003 :=
  of_decide_eq_true checkedBatch1000.2.2.2.1

theorem checked1004 : fastSearch 0 10 [0, 1, 3, 6, 7, 2, 5, 4] = out1004 :=
  of_decide_eq_true checkedBatch1000.2.2.2.2

def out1005 : List Schedule := []

def out1006 : List Schedule := []

def out1007 : List Schedule := []

def out1008 : List Schedule := []

private theorem checkedBatch1005 :
    (decide (fastSearch 0 10 [3, 1, 0, 6, 7, 2, 5, 4] = out1005) = true) ∧
    (decide (fastSearch 0 10 [1, 0, 6, 3, 7, 2, 5, 4] = out1006) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 3, 1, 7, 2, 5, 4] = out1007) = true) ∧
    (decide (fastSearch 0 10 [6, 3, 1, 0, 7, 2, 5, 4] = out1008) = true) ∧
    (decide (fastNext 0 [0, 1, 3, 6, 2, 7, 4, 5] = [[[0], [1, 3, 6], [2], [7], [4], [5]],
      [[0], [1, 3], [6], [2, 7], [4], [5]],
      [[0], [1], [3, 6], [2, 7], [4], [5]],
      [[0, 1, 3, 6], [2, 7], [4], [5]],
      [[0], [1, 3], [6], [2], [7], [4, 5]],
      [[0], [1], [3, 6], [2], [7], [4, 5]],
      [[0, 1, 3, 6], [2], [7], [4, 5]],
      [[0], [1], [3], [6], [2, 7], [4, 5]],
      [[0, 1, 3], [6], [2, 7], [4, 5]],
      [[0, 1], [3, 6], [2, 7], [4, 5]],
      [[0], [1, 3, 6], [2, 7], [4, 5]],
      [[0, 1, 3, 6], [2, 7], [4, 5]]]) = true) := by decide +kernel

theorem checked1005 : fastSearch 0 10 [3, 1, 0, 6, 7, 2, 5, 4] = out1005 :=
  of_decide_eq_true checkedBatch1005.1

theorem checked1006 : fastSearch 0 10 [1, 0, 6, 3, 7, 2, 5, 4] = out1006 :=
  of_decide_eq_true checkedBatch1005.2.1

theorem checked1007 : fastSearch 0 10 [0, 6, 3, 1, 7, 2, 5, 4] = out1007 :=
  of_decide_eq_true checkedBatch1005.2.2.1

theorem checked1008 : fastSearch 0 10 [6, 3, 1, 0, 7, 2, 5, 4] = out1008 :=
  of_decide_eq_true checkedBatch1005.2.2.2.1

theorem next1009 : fastNext 0 [0, 1, 3, 6, 2, 7, 4, 5] = [[[0], [1, 3, 6], [2], [7], [4], [5]], [[0], [1, 3], [6], [2, 7], [4], [5]], [[0], [1], [3, 6], [2, 7], [4], [5]], [[0, 1, 3, 6], [2, 7], [4], [5]], [[0], [1, 3], [6], [2], [7], [4, 5]], [[0], [1], [3, 6], [2], [7], [4, 5]], [[0, 1, 3, 6], [2], [7], [4, 5]], [[0], [1], [3], [6], [2, 7], [4, 5]], [[0, 1, 3], [6], [2, 7], [4, 5]], [[0, 1], [3, 6], [2, 7], [4, 5]], [[0], [1, 3, 6], [2, 7], [4, 5]], [[0, 1, 3, 6], [2, 7], [4, 5]]] :=
  of_decide_eq_true checkedBatch1005.2.2.2.2

def out1010 : List Schedule := []

def out1012 : List Schedule := []

def out1013 : List Schedule := []

def out1014 : List Schedule := []

private theorem checkedBatch1010 :
    (decide (fastSearch 0 11 [3, 1, 0, 6, 2, 7, 4, 5] = out1010) = true) ∧
    (decide (fastNext 0 [0, 1, 3, 2, 6, 4, 7, 5] = [[[0], [1, 3], [2, 6], [4], [7], [5]],
      [[0], [1, 3], [2], [6], [4, 7], [5]],
      [[0], [1], [3], [2, 6], [4, 7], [5]],
      [[0, 1, 3], [2, 6], [4, 7], [5]]]) = true) ∧
    (decide (fastSearch 0 12 [3, 1, 0, 2, 6, 4, 7, 5] = out1012) = true) ∧
    (decide (fastSearch 0 12 [0, 3, 1, 6, 4, 2, 7, 5] = out1013) = true) ∧
    (decide (fastSearch 0 12 [3, 1, 0, 6, 4, 2, 7, 5] = out1014) = true) := by decide +kernel

theorem checked1010 : fastSearch 0 11 [3, 1, 0, 6, 2, 7, 4, 5] = out1010 :=
  of_decide_eq_true checkedBatch1010.1

theorem next1011 : fastNext 0 [0, 1, 3, 2, 6, 4, 7, 5] = [[[0], [1, 3], [2, 6], [4], [7], [5]], [[0], [1, 3], [2], [6], [4, 7], [5]], [[0], [1], [3], [2, 6], [4, 7], [5]], [[0, 1, 3], [2, 6], [4, 7], [5]]] :=
  of_decide_eq_true checkedBatch1010.2.1

theorem checked1012 : fastSearch 0 12 [3, 1, 0, 2, 6, 4, 7, 5] = out1012 :=
  of_decide_eq_true checkedBatch1010.2.2.1

theorem checked1013 : fastSearch 0 12 [0, 3, 1, 6, 4, 2, 7, 5] = out1013 :=
  of_decide_eq_true checkedBatch1010.2.2.2.1

theorem checked1014 : fastSearch 0 12 [3, 1, 0, 6, 4, 2, 7, 5] = out1014 :=
  of_decide_eq_true checkedBatch1010.2.2.2.2

def out1016 : List Schedule := []

def out1017 : List Schedule := []

def out1018 : List Schedule := []

def out1019 : List Schedule := []

private theorem checkedBatch1015 :
    (decide (fastNext 0 [0, 1, 3, 2, 4, 6, 5, 7] = [[[0], [1, 3], [2, 4], [6], [5], [7]],
      [[0], [1, 3], [2], [4, 6], [5], [7]],
      [[0], [1], [3], [2, 4, 6], [5], [7]],
      [[0, 1], [3], [2, 4, 6], [5], [7]],
      [[0, 1, 3], [2, 4, 6], [5], [7]],
      [[0], [1, 3], [2], [4], [6], [5, 7]],
      [[0], [1], [3], [2, 4], [6], [5, 7]],
      [[0, 1, 3], [2, 4], [6], [5, 7]],
      [[0], [1], [3], [2], [4, 6], [5, 7]],
      [[0, 1, 3], [2], [4, 6], [5, 7]],
      [[0], [1, 3], [2, 4, 6], [5, 7]],
      [[0, 1, 3], [2, 4, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 0 13 [3, 2, 1, 0, 4, 6, 5, 7] = out1016) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 2, 6, 3, 1, 5, 7] = out1017) = true) ∧
    (decide (fastSearch 0 11 [4, 0, 2, 6, 3, 1, 5, 7] = out1018) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 2, 1, 6, 3, 7, 5] = out1019) = true) := by decide +kernel

theorem next1015 : fastNext 0 [0, 1, 3, 2, 4, 6, 5, 7] = [[[0], [1, 3], [2, 4], [6], [5], [7]], [[0], [1, 3], [2], [4, 6], [5], [7]], [[0], [1], [3], [2, 4, 6], [5], [7]], [[0, 1], [3], [2, 4, 6], [5], [7]], [[0, 1, 3], [2, 4, 6], [5], [7]], [[0], [1, 3], [2], [4], [6], [5, 7]], [[0], [1], [3], [2, 4], [6], [5, 7]], [[0, 1, 3], [2, 4], [6], [5, 7]], [[0], [1], [3], [2], [4, 6], [5, 7]], [[0, 1, 3], [2], [4, 6], [5, 7]], [[0], [1, 3], [2, 4, 6], [5, 7]], [[0, 1, 3], [2, 4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch1015.1

theorem checked1016 : fastSearch 0 13 [3, 2, 1, 0, 4, 6, 5, 7] = out1016 :=
  of_decide_eq_true checkedBatch1015.2.1

theorem checked1017 : fastSearch 0 11 [0, 4, 2, 6, 3, 1, 5, 7] = out1017 :=
  of_decide_eq_true checkedBatch1015.2.2.1

theorem checked1018 : fastSearch 0 11 [4, 0, 2, 6, 3, 1, 5, 7] = out1018 :=
  of_decide_eq_true checkedBatch1015.2.2.2.1

theorem checked1019 : fastSearch 0 11 [0, 4, 2, 1, 6, 3, 7, 5] = out1019 :=
  of_decide_eq_true checkedBatch1015.2.2.2.2

end MarkedDeterminantCoverage0
