/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction50
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction50.checked1000
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1000 : List Schedule := []

def out1001 : List Schedule := []

def out1002 : List Schedule := []

def out1003 : List Schedule := []

def out1004 : List Schedule := []

private theorem checkedBatch1000 :
    (decide (fastSearch 3 9 [0, 5, 2, 3, 7, 6, 4, 1] = out1000) = true) ∧
    (decide (fastSearch 3 9 [0, 5, 3, 2, 7, 6, 4, 1] = out1001) = true) ∧
    (decide (fastSearch 3 9 [0, 5, 2, 7, 3, 6, 4, 1] = out1002) = true) ∧
    (decide (fastSearch 3 9 [0, 5, 7, 3, 2, 6, 4, 1] = out1003) = true) ∧
    (decide (fastSearch 3 9 [5, 0, 7, 3, 2, 6, 4, 1] = out1004) = true) := by decide +kernel

theorem checked1000 : fastSearch 3 9 [0, 5, 2, 3, 7, 6, 4, 1] = out1000 :=
  of_decide_eq_true checkedBatch1000.1

theorem checked1001 : fastSearch 3 9 [0, 5, 3, 2, 7, 6, 4, 1] = out1001 :=
  of_decide_eq_true checkedBatch1000.2.1

theorem checked1002 : fastSearch 3 9 [0, 5, 2, 7, 3, 6, 4, 1] = out1002 :=
  of_decide_eq_true checkedBatch1000.2.2.1

theorem checked1003 : fastSearch 3 9 [0, 5, 7, 3, 2, 6, 4, 1] = out1003 :=
  of_decide_eq_true checkedBatch1000.2.2.2.1

theorem checked1004 : fastSearch 3 9 [5, 0, 7, 3, 2, 6, 4, 1] = out1004 :=
  of_decide_eq_true checkedBatch1000.2.2.2.2

def out1006 : List Schedule := [[[[2], [0, 5], [3], [1, 7], [6], [4]], [[2], [5], [0, 3, 7], [1], [6], [4]], [[2], [5, 7], [3], [0], [1, 6], [4]], [[2, 7], [5], [3], [0, 6], [1], [4]], [[7], [2], [5], [3, 6], [0, 1, 4]], [[7], [2, 5, 6], [3], [4], [1], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [0, 5], [3], [1, 7], [6], [4]], [[2], [5], [0, 3, 7], [1], [6], [4]], [[2], [5], [7], [3], [0, 1, 6], [4]], [[2, 5, 7], [3, 6], [1], [0], [4]], [[7], [5], [2, 6], [3], [1], [0, 4]], [[7], [5, 6], [2], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

def out1007 : List Schedule := []

def out1008 : List Schedule := []

def out1009 : List Schedule := []

private theorem checkedBatch1005 :
    (decide (fastNext 3 [0, 5, 2, 3, 7, 1, 4, 6] = [[[0], [5], [2, 3, 7], [1], [4], [6]],
      [[0, 5], [2], [3], [7], [1, 4], [6]],
      [[0, 5], [2, 3, 7], [1, 4], [6]],
      [[0, 5], [2], [3], [7], [1], [4, 6]],
      [[0, 5], [2, 3, 7], [1], [4, 6]],
      [[0], [5], [2], [3], [7], [1, 4, 6]],
      [[0], [5], [2, 3], [7], [1, 4, 6]],
      [[0], [5], [2], [3, 7], [1, 4, 6]],
      [[0], [5], [2, 3, 7], [1, 4, 6]],
      [[0, 5], [2, 3, 7], [1, 4, 6]]]) = true) ∧
    (decide (fastSearch 3 10 [2, 0, 5, 3, 1, 7, 6, 4] = out1006) = true) ∧
    (decide (fastSearch 3 10 [0, 5, 2, 3, 1, 7, 6, 4] = out1007) = true) ∧
    (decide (fastSearch 3 10 [0, 2, 5, 3, 7, 1, 6, 4] = out1008) = true) ∧
    (decide (fastSearch 3 10 [5, 2, 0, 3, 7, 1, 6, 4] = out1009) = true) := by decide +kernel

theorem next1005 : fastNext 3 [0, 5, 2, 3, 7, 1, 4, 6] = [[[0], [5], [2, 3, 7], [1], [4], [6]], [[0, 5], [2], [3], [7], [1, 4], [6]], [[0, 5], [2, 3, 7], [1, 4], [6]], [[0, 5], [2], [3], [7], [1], [4, 6]], [[0, 5], [2, 3, 7], [1], [4, 6]], [[0], [5], [2], [3], [7], [1, 4, 6]], [[0], [5], [2, 3], [7], [1, 4, 6]], [[0], [5], [2], [3, 7], [1, 4, 6]], [[0], [5], [2, 3, 7], [1, 4, 6]], [[0, 5], [2, 3, 7], [1, 4, 6]]] :=
  of_decide_eq_true checkedBatch1005.1

theorem checked1006 : fastSearch 3 10 [2, 0, 5, 3, 1, 7, 6, 4] = out1006 :=
  of_decide_eq_true checkedBatch1005.2.1

theorem checked1007 : fastSearch 3 10 [0, 5, 2, 3, 1, 7, 6, 4] = out1007 :=
  of_decide_eq_true checkedBatch1005.2.2.1

theorem checked1008 : fastSearch 3 10 [0, 2, 5, 3, 7, 1, 6, 4] = out1008 :=
  of_decide_eq_true checkedBatch1005.2.2.2.1

theorem checked1009 : fastSearch 3 10 [5, 2, 0, 3, 7, 1, 6, 4] = out1009 :=
  of_decide_eq_true checkedBatch1005.2.2.2.2

def out1011 : List Schedule := [[[[2], [0, 7], [3], [1, 5], [4], [6]], [[2], [7], [0], [3], [5], [1, 4, 6]], [[2, 7], [0, 3, 5, 6], [4], [1]], [[7], [2, 6], [5], [3], [0, 4], [1]], [[7], [6], [2, 5], [3], [4], [0, 1]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [0], [7], [3], [1, 5], [4, 6]], [[2], [0, 7], [3], [5], [1, 6], [4]], [[2], [7], [0, 3, 5], [6], [1], [4]], [[2, 7], [5], [3], [0, 6], [1], [4]], [[7], [2], [5], [3, 6], [0, 1, 4]], [[7], [2, 5, 6], [3], [4], [1], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [0], [7], [3], [1, 5], [4, 6]], [[2], [0, 7], [3], [5], [1, 6], [4]], [[2, 7], [0, 3, 5, 6], [1, 4]], [[7], [2, 6], [5], [3], [0, 4], [1]], [[7], [6], [2, 5], [3], [4], [0, 1]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

def out1012 : List Schedule := []

def out1014 : List Schedule := []

private theorem checkedBatch1010 :
    (decide (fastNext 3 [0, 2, 5, 3, 1, 7, 4, 6] = [[[0, 2, 5], [3], [1], [7], [4], [6]],
      [[0, 2], [5], [3], [1, 7], [4], [6]],
      [[0], [2, 5], [3], [1, 7], [4], [6]],
      [[0, 2], [5], [3], [1], [7], [4, 6]],
      [[0], [2, 5], [3], [1], [7], [4, 6]],
      [[0], [2], [5], [3], [1, 7], [4, 6]],
      [[0, 2, 5], [3], [1, 7], [4, 6]]]) = true) ∧
    (decide (fastSearch 3 10 [2, 0, 7, 3, 1, 5, 4, 6] = out1011) = true) ∧
    (decide (fastSearch 3 10 [2, 7, 3, 1, 0, 5, 6, 4] = out1012) = true) ∧
    (decide (fastNext 3 [2, 0, 1, 3, 7, 5, 4, 6] = [[[2], [0], [1, 3, 7], [5], [4], [6]],
      [[2], [0, 1], [3], [7], [5], [4, 6]],
      [[2], [0, 1, 3, 7], [5], [4, 6]]]) = true) ∧
    (decide (fastSearch 3 11 [2, 0, 7, 5, 3, 1, 4, 6] = out1014) = true) := by decide +kernel

theorem next1010 : fastNext 3 [0, 2, 5, 3, 1, 7, 4, 6] = [[[0, 2, 5], [3], [1], [7], [4], [6]], [[0, 2], [5], [3], [1, 7], [4], [6]], [[0], [2, 5], [3], [1, 7], [4], [6]], [[0, 2], [5], [3], [1], [7], [4, 6]], [[0], [2, 5], [3], [1], [7], [4, 6]], [[0], [2], [5], [3], [1, 7], [4, 6]], [[0, 2, 5], [3], [1, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch1010.1

theorem checked1011 : fastSearch 3 10 [2, 0, 7, 3, 1, 5, 4, 6] = out1011 :=
  of_decide_eq_true checkedBatch1010.2.1

theorem checked1012 : fastSearch 3 10 [2, 7, 3, 1, 0, 5, 6, 4] = out1012 :=
  of_decide_eq_true checkedBatch1010.2.2.1

theorem next1013 : fastNext 3 [2, 0, 1, 3, 7, 5, 4, 6] = [[[2], [0], [1, 3, 7], [5], [4], [6]], [[2], [0, 1], [3], [7], [5], [4, 6]], [[2], [0, 1, 3, 7], [5], [4, 6]]] :=
  of_decide_eq_true checkedBatch1010.2.2.2.1

theorem checked1014 : fastSearch 3 11 [2, 0, 7, 5, 3, 1, 4, 6] = out1014 :=
  of_decide_eq_true checkedBatch1010.2.2.2.2

def out1015 : List Schedule := [[[[2], [0], [1, 3, 5], [7], [6], [4]], [[2], [0, 5], [3], [1, 7], [6], [4]], [[2], [5], [0, 3, 7], [1], [6], [4]], [[2], [5, 7], [3], [0], [1, 6], [4]], [[2, 7], [5], [3], [0, 6], [1], [4]], [[7], [2], [5], [3, 6], [0, 1, 4]], [[7], [2, 5, 6], [3], [4], [1], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [0], [1, 3, 5], [7], [6], [4]], [[2], [0, 5], [3], [1, 7], [6], [4]], [[2], [5], [0, 3, 7], [1], [6], [4]], [[2], [5], [7], [3], [0, 1, 6], [4]], [[2, 5, 7], [3, 6], [1], [0], [4]], [[7], [5], [2, 6], [3], [1], [0, 4]], [[7], [5, 6], [2], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

def out1016 : List Schedule := [[[[2], [0, 5], [3], [1, 7], [6], [4]], [[2], [5], [0, 3, 7], [1], [6], [4]], [[2], [5, 7], [3], [0], [1, 6], [4]], [[2, 7], [5], [3], [0, 6], [1], [4]], [[7], [2], [5], [3, 6], [0, 1, 4]], [[7], [2, 5, 6], [3], [4], [1], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [0, 5], [3], [1, 7], [6], [4]], [[2], [5], [0, 3, 7], [1], [6], [4]], [[2], [5], [7], [3], [0, 1, 6], [4]], [[2, 5, 7], [3, 6], [1], [0], [4]], [[7], [5], [2, 6], [3], [1], [0, 4]], [[7], [5, 6], [2], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

def out1017 : List Schedule := [[[[0, 2], [7], [3], [1, 5], [6], [4]], [[2], [0, 7], [3], [5], [1, 6], [4]], [[2], [7], [0, 3, 5], [6], [1], [4]], [[2, 7], [5], [3], [0, 6], [1], [4]], [[7], [2], [5], [3, 6], [0, 1, 4]], [[7], [2, 5, 6], [3], [4], [1], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[0, 2], [7], [3], [1, 5], [6], [4]], [[2], [0, 7], [3], [5], [1, 6], [4]], [[2, 7], [0, 3, 5, 6], [1, 4]], [[7], [2, 6], [5], [3], [0, 4], [1]], [[7], [6], [2, 5], [3], [4], [0, 1]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[0], [2], [7], [3], [1, 5, 6], [4]], [[0, 2, 7], [3, 6], [5], [1], [4]], [[7], [2], [0, 6], [3], [5], [1, 4]], [[7], [2], [6], [0, 3, 5], [4], [1]], [[7], [2, 6], [5], [3], [0, 4], [1]], [[7], [6], [2, 5], [3], [4], [0, 1]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

def out1018 : List Schedule := []

private theorem checkedBatch1015 :
    (decide (fastSearch 3 11 [2, 0, 1, 3, 5, 7, 6, 4] = out1015) = true) ∧
    (decide (fastSearch 3 11 [2, 0, 5, 3, 1, 7, 6, 4] = out1016) = true) ∧
    (decide (fastSearch 3 10 [0, 2, 7, 3, 1, 5, 6, 4] = out1017) = true) ∧
    (decide (fastSearch 3 10 [2, 0, 7, 3, 1, 6, 5, 4] = out1018) = true) ∧
    (decide (fastNext 3 [0, 2, 1, 3, 7, 5, 6, 4] = [[[0], [2], [1, 3, 7], [5], [6], [4]],
      [[0, 2], [1], [3], [7], [5, 6], [4]],
      [[0, 2], [1, 3, 7], [5, 6], [4]]]) = true) := by decide +kernel

theorem checked1015 : fastSearch 3 11 [2, 0, 1, 3, 5, 7, 6, 4] = out1015 :=
  of_decide_eq_true checkedBatch1015.1

theorem checked1016 : fastSearch 3 11 [2, 0, 5, 3, 1, 7, 6, 4] = out1016 :=
  of_decide_eq_true checkedBatch1015.2.1

theorem checked1017 : fastSearch 3 10 [0, 2, 7, 3, 1, 5, 6, 4] = out1017 :=
  of_decide_eq_true checkedBatch1015.2.2.1

theorem checked1018 : fastSearch 3 10 [2, 0, 7, 3, 1, 6, 5, 4] = out1018 :=
  of_decide_eq_true checkedBatch1015.2.2.2.1

theorem next1019 : fastNext 3 [0, 2, 1, 3, 7, 5, 6, 4] = [[[0], [2], [1, 3, 7], [5], [6], [4]], [[0, 2], [1], [3], [7], [5, 6], [4]], [[0, 2], [1, 3, 7], [5, 6], [4]]] :=
  of_decide_eq_true checkedBatch1015.2.2.2.2

end MarkedDeterminantCoverage3
