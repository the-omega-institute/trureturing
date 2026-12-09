/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction50
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction50.checked1000
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1000 : List Schedule := []

def out1001 : List Schedule := []

def out1002 : List Schedule := []

private theorem checkedBatch1000 :
    (decide (fastSearch 4 11 [4, 1, 7, 3, 0, 5, 2, 6] = out1000) = true) ∧
    (decide (fastSearch 4 11 [1, 4, 3, 0, 7, 5, 6, 2] = out1001) = true) ∧
    (decide (fastSearch 4 11 [1, 4, 0, 7, 3, 5, 6, 2] = out1002) = true) ∧
    (decide (fastNext 4 [1, 4, 0, 3, 7, 5, 2, 6] = [[[1], [4], [0, 3, 7], [5], [2], [6]],
      [[1, 4], [0, 3, 7], [5], [2], [6]],
      [[1], [4], [0, 3], [7], [5], [2, 6]],
      [[1], [4], [0], [3, 7], [5], [2, 6]]]) = true) ∧
    (decide (fastNext 4 [1, 0, 4, 3, 2, 5, 7, 6] = [[[1], [0], [4], [3], [2, 5, 7], [6]],
      [[1], [0, 4], [3], [2, 5, 7], [6]]]) = true) := by decide +kernel

theorem checked1000 : fastSearch 4 11 [4, 1, 7, 3, 0, 5, 2, 6] = out1000 :=
  of_decide_eq_true checkedBatch1000.1

theorem checked1001 : fastSearch 4 11 [1, 4, 3, 0, 7, 5, 6, 2] = out1001 :=
  of_decide_eq_true checkedBatch1000.2.1

theorem checked1002 : fastSearch 4 11 [1, 4, 0, 7, 3, 5, 6, 2] = out1002 :=
  of_decide_eq_true checkedBatch1000.2.2.1

theorem next1003 : fastNext 4 [1, 4, 0, 3, 7, 5, 2, 6] = [[[1], [4], [0, 3, 7], [5], [2], [6]], [[1, 4], [0, 3, 7], [5], [2], [6]], [[1], [4], [0, 3], [7], [5], [2, 6]], [[1], [4], [0], [3, 7], [5], [2, 6]]] :=
  of_decide_eq_true checkedBatch1000.2.2.2.1

theorem next1004 : fastNext 4 [1, 0, 4, 3, 2, 5, 7, 6] = [[[1], [0], [4], [3], [2, 5, 7], [6]], [[1], [0, 4], [3], [2, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch1000.2.2.2.2

def out1005 : List Schedule := []

def out1006 : List Schedule := []

def out1007 : List Schedule := []

def out1008 : List Schedule := []

def out1009 : List Schedule := []

private theorem checkedBatch1005 :
    (decide (fastSearch 4 13 [0, 4, 3, 2, 1, 5, 7, 6] = out1005) = true) ∧
    (decide (fastSearch 4 13 [4, 3, 2, 1, 0, 5, 7, 6] = out1006) = true) ∧
    (decide (fastSearch 4 11 [3, 1, 5, 0, 2, 4, 7, 6] = out1007) = true) ∧
    (decide (fastSearch 4 10 [3, 1, 5, 0, 7, 4, 2, 6] = out1008) = true) ∧
    (decide (fastSearch 4 10 [3, 1, 0, 7, 5, 4, 2, 6] = out1009) = true) := by decide +kernel

theorem checked1005 : fastSearch 4 13 [0, 4, 3, 2, 1, 5, 7, 6] = out1005 :=
  of_decide_eq_true checkedBatch1005.1

theorem checked1006 : fastSearch 4 13 [4, 3, 2, 1, 0, 5, 7, 6] = out1006 :=
  of_decide_eq_true checkedBatch1005.2.1

theorem checked1007 : fastSearch 4 11 [3, 1, 5, 0, 2, 4, 7, 6] = out1007 :=
  of_decide_eq_true checkedBatch1005.2.2.1

theorem checked1008 : fastSearch 4 10 [3, 1, 5, 0, 7, 4, 2, 6] = out1008 :=
  of_decide_eq_true checkedBatch1005.2.2.2.1

theorem checked1009 : fastSearch 4 10 [3, 1, 0, 7, 5, 4, 2, 6] = out1009 :=
  of_decide_eq_true checkedBatch1005.2.2.2.2

def out1010 : List Schedule := []

def out1011 : List Schedule := []

def out1012 : List Schedule := []

def out1013 : List Schedule := []

def out1014 : List Schedule := []

private theorem checkedBatch1010 :
    (decide (fastSearch 4 10 [1, 3, 7, 5, 0, 4, 2, 6] = out1010) = true) ∧
    (decide (fastSearch 4 10 [3, 1, 0, 5, 7, 4, 6, 2] = out1011) = true) ∧
    (decide (fastSearch 4 10 [1, 3, 5, 0, 7, 4, 6, 2] = out1012) = true) ∧
    (decide (fastSearch 4 10 [1, 3, 0, 7, 5, 4, 6, 2] = out1013) = true) ∧
    (decide (fastSearch 4 10 [3, 1, 7, 5, 0, 4, 6, 2] = out1014) = true) := by decide +kernel

theorem checked1010 : fastSearch 4 10 [1, 3, 7, 5, 0, 4, 2, 6] = out1010 :=
  of_decide_eq_true checkedBatch1010.1

theorem checked1011 : fastSearch 4 10 [3, 1, 0, 5, 7, 4, 6, 2] = out1011 :=
  of_decide_eq_true checkedBatch1010.2.1

theorem checked1012 : fastSearch 4 10 [1, 3, 5, 0, 7, 4, 6, 2] = out1012 :=
  of_decide_eq_true checkedBatch1010.2.2.1

theorem checked1013 : fastSearch 4 10 [1, 3, 0, 7, 5, 4, 6, 2] = out1013 :=
  of_decide_eq_true checkedBatch1010.2.2.2.1

theorem checked1014 : fastSearch 4 10 [3, 1, 7, 5, 0, 4, 6, 2] = out1014 :=
  of_decide_eq_true checkedBatch1010.2.2.2.2

def out1016 : List Schedule := []

def out1019 : List Schedule := []

private theorem checkedBatch1015 :
    (decide (fastNext 4 [1, 3, 0, 5, 7, 4, 2, 6] = [[[1, 3], [0, 5], [7], [4], [2], [6]],
      [[1, 3], [0], [5, 7], [4], [2], [6]],
      [[1], [3], [0, 5, 7], [4], [2], [6]],
      [[1, 3], [0], [5], [7], [4], [2, 6]],
      [[1], [3], [0, 5], [7], [4], [2, 6]],
      [[1], [3], [0], [5, 7], [4], [2, 6]],
      [[1, 3], [0, 5, 7], [4], [2, 6]]]) = true) ∧
    (decide (fastSearch 4 11 [3, 1, 5, 0, 7, 4, 2, 6] = out1016) = true) ∧
    (decide (fastNext 4 [1, 3, 0, 5, 2, 4, 7, 6] = [[[1, 3], [0, 5], [2], [4], [7], [6]],
      [[1], [3], [0], [5], [2, 4, 7], [6]],
      [[1, 3], [0, 5], [2, 4, 7], [6]]]) = true) ∧
    (decide (fastNext 4 [1, 0, 3, 2, 5, 4, 7, 6] = [[[1], [0, 3], [2, 5], [4], [7], [6]]]) = true) ∧
    (decide (fastSearch 4 13 [3, 2, 1, 0, 5, 4, 7, 6] = out1019) = true) := by decide +kernel

theorem next1015 : fastNext 4 [1, 3, 0, 5, 7, 4, 2, 6] = [[[1, 3], [0, 5], [7], [4], [2], [6]], [[1, 3], [0], [5, 7], [4], [2], [6]], [[1], [3], [0, 5, 7], [4], [2], [6]], [[1, 3], [0], [5], [7], [4], [2, 6]], [[1], [3], [0, 5], [7], [4], [2, 6]], [[1], [3], [0], [5, 7], [4], [2, 6]], [[1, 3], [0, 5, 7], [4], [2, 6]]] :=
  of_decide_eq_true checkedBatch1015.1

theorem checked1016 : fastSearch 4 11 [3, 1, 5, 0, 7, 4, 2, 6] = out1016 :=
  of_decide_eq_true checkedBatch1015.2.1

theorem next1017 : fastNext 4 [1, 3, 0, 5, 2, 4, 7, 6] = [[[1, 3], [0, 5], [2], [4], [7], [6]], [[1], [3], [0], [5], [2, 4, 7], [6]], [[1, 3], [0, 5], [2, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch1015.2.2.1

theorem next1018 : fastNext 4 [1, 0, 3, 2, 5, 4, 7, 6] = [[[1], [0, 3], [2, 5], [4], [7], [6]]] :=
  of_decide_eq_true checkedBatch1015.2.2.2.1

theorem checked1019 : fastSearch 4 13 [3, 2, 1, 0, 5, 4, 7, 6] = out1019 :=
  of_decide_eq_true checkedBatch1015.2.2.2.2

end MarkedDeterminantCoverage4
