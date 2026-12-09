/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction50
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction50.next1000
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1001 : List Schedule := []

def out1002 : List Schedule := []

def out1003 : List Schedule := []

def out1004 : List Schedule := []

private theorem checkedBatch1000 :
    (decide (fastNext 7 [2, 0, 1, 5, 6, 3, 4, 7] = [[[2], [0, 1, 5], [6], [3], [4], [7]],
      [[2], [0, 1], [5, 6], [3], [4], [7]],
      [[2], [0], [1, 5, 6], [3], [4], [7]],
      [[2], [0, 1], [5], [6], [3, 4], [7]],
      [[2], [0], [1, 5], [6], [3, 4], [7]],
      [[2], [0], [1], [5, 6], [3, 4], [7]],
      [[2], [0, 1, 5], [6], [3], [4, 7]],
      [[2], [0], [1, 5, 6], [3], [4, 7]],
      [[2], [0, 1, 5, 6], [3], [4, 7]],
      [[2], [0, 1, 5], [6], [3, 4, 7]],
      [[2], [0, 1], [5, 6], [3, 4, 7]],
      [[2], [0], [1, 5, 6], [3, 4, 7]],
      [[2], [0, 1, 5, 6], [3, 4, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [5, 2, 0, 1, 6, 3, 4, 7] = out1001) = true) ∧
    (decide (fastSearch 7 9 [2, 6, 5, 0, 1, 3, 4, 7] = out1002) = true) ∧
    (decide (fastSearch 7 9 [2, 5, 0, 6, 3, 1, 4, 7] = out1003) = true) ∧
    (decide (fastSearch 7 9 [2, 0, 6, 5, 3, 1, 4, 7] = out1004) = true) := by decide +kernel

theorem next1000 : fastNext 7 [2, 0, 1, 5, 6, 3, 4, 7] = [[[2], [0, 1, 5], [6], [3], [4], [7]], [[2], [0, 1], [5, 6], [3], [4], [7]], [[2], [0], [1, 5, 6], [3], [4], [7]], [[2], [0, 1], [5], [6], [3, 4], [7]], [[2], [0], [1, 5], [6], [3, 4], [7]], [[2], [0], [1], [5, 6], [3, 4], [7]], [[2], [0, 1, 5], [6], [3], [4, 7]], [[2], [0], [1, 5, 6], [3], [4, 7]], [[2], [0, 1, 5, 6], [3], [4, 7]], [[2], [0, 1, 5], [6], [3, 4, 7]], [[2], [0, 1], [5, 6], [3, 4, 7]], [[2], [0], [1, 5, 6], [3, 4, 7]], [[2], [0, 1, 5, 6], [3, 4, 7]]] :=
  of_decide_eq_true checkedBatch1000.1

theorem checked1001 : fastSearch 7 10 [5, 2, 0, 1, 6, 3, 4, 7] = out1001 :=
  of_decide_eq_true checkedBatch1000.2.1

theorem checked1002 : fastSearch 7 9 [2, 6, 5, 0, 1, 3, 4, 7] = out1002 :=
  of_decide_eq_true checkedBatch1000.2.2.1

theorem checked1003 : fastSearch 7 9 [2, 5, 0, 6, 3, 1, 4, 7] = out1003 :=
  of_decide_eq_true checkedBatch1000.2.2.2.1

theorem checked1004 : fastSearch 7 9 [2, 0, 6, 5, 3, 1, 4, 7] = out1004 :=
  of_decide_eq_true checkedBatch1000.2.2.2.2

def out1005 : List Schedule := []

def out1006 : List Schedule := []

def out1007 : List Schedule := []

def out1008 : List Schedule := []

def out1009 : List Schedule := []

private theorem checkedBatch1005 :
    (decide (fastSearch 7 9 [2, 0, 6, 5, 1, 4, 3, 7] = out1005) = true) ∧
    (decide (fastSearch 7 9 [2, 0, 5, 6, 4, 3, 1, 7] = out1006) = true) ∧
    (decide (fastSearch 7 9 [2, 6, 5, 0, 4, 3, 1, 7] = out1007) = true) ∧
    (decide (fastSearch 7 9 [2, 6, 5, 0, 1, 3, 7, 4] = out1008) = true) ∧
    (decide (fastSearch 7 9 [2, 6, 5, 0, 1, 7, 4, 3] = out1009) = true) := by decide +kernel

theorem checked1005 : fastSearch 7 9 [2, 0, 6, 5, 1, 4, 3, 7] = out1005 :=
  of_decide_eq_true checkedBatch1005.1

theorem checked1006 : fastSearch 7 9 [2, 0, 5, 6, 4, 3, 1, 7] = out1006 :=
  of_decide_eq_true checkedBatch1005.2.1

theorem checked1007 : fastSearch 7 9 [2, 6, 5, 0, 4, 3, 1, 7] = out1007 :=
  of_decide_eq_true checkedBatch1005.2.2.1

theorem checked1008 : fastSearch 7 9 [2, 6, 5, 0, 1, 3, 7, 4] = out1008 :=
  of_decide_eq_true checkedBatch1005.2.2.2.1

theorem checked1009 : fastSearch 7 9 [2, 6, 5, 0, 1, 7, 4, 3] = out1009 :=
  of_decide_eq_true checkedBatch1005.2.2.2.2

def out1010 : List Schedule := []

def out1011 : List Schedule := []

def out1012 : List Schedule := []

def out1014 : List Schedule := []

private theorem checkedBatch1010 :
    (decide (fastSearch 7 9 [2, 5, 0, 6, 7, 4, 3, 1] = out1010) = true) ∧
    (decide (fastSearch 7 9 [2, 0, 6, 5, 7, 4, 3, 1] = out1011) = true) ∧
    (decide (fastSearch 7 9 [2, 6, 5, 0, 7, 4, 3, 1] = out1012) = true) ∧
    (decide (fastNext 7 [2, 0, 5, 6, 1, 3, 4, 7] = [[[2], [0, 5, 6], [1], [3], [4], [7]],
      [[2], [0, 5], [6], [1, 3], [4], [7]],
      [[2], [0], [5, 6], [1, 3], [4], [7]],
      [[2], [0, 5], [6], [1], [3, 4], [7]],
      [[2], [0], [5, 6], [1], [3, 4], [7]],
      [[2], [0], [5], [6], [1, 3, 4], [7]],
      [[2], [0, 5, 6], [1, 3, 4], [7]],
      [[2], [0, 5, 6], [1], [3], [4, 7]],
      [[2], [0, 5, 6], [1], [3, 4, 7]],
      [[2], [0, 5], [6], [1, 3, 4, 7]],
      [[2], [0], [5, 6], [1, 3, 4, 7]],
      [[2], [0, 5, 6], [1, 3, 4, 7]]]) = true) ∧
    (decide (fastSearch 7 9 [5, 0, 6, 2, 1, 3, 4, 7] = out1014) = true) := by decide +kernel

theorem checked1010 : fastSearch 7 9 [2, 5, 0, 6, 7, 4, 3, 1] = out1010 :=
  of_decide_eq_true checkedBatch1010.1

theorem checked1011 : fastSearch 7 9 [2, 0, 6, 5, 7, 4, 3, 1] = out1011 :=
  of_decide_eq_true checkedBatch1010.2.1

theorem checked1012 : fastSearch 7 9 [2, 6, 5, 0, 7, 4, 3, 1] = out1012 :=
  of_decide_eq_true checkedBatch1010.2.2.1

theorem next1013 : fastNext 7 [2, 0, 5, 6, 1, 3, 4, 7] = [[[2], [0, 5, 6], [1], [3], [4], [7]], [[2], [0, 5], [6], [1, 3], [4], [7]], [[2], [0], [5, 6], [1, 3], [4], [7]], [[2], [0, 5], [6], [1], [3, 4], [7]], [[2], [0], [5, 6], [1], [3, 4], [7]], [[2], [0], [5], [6], [1, 3, 4], [7]], [[2], [0, 5, 6], [1, 3, 4], [7]], [[2], [0, 5, 6], [1], [3], [4, 7]], [[2], [0, 5, 6], [1], [3, 4, 7]], [[2], [0, 5], [6], [1, 3, 4, 7]], [[2], [0], [5, 6], [1, 3, 4, 7]], [[2], [0, 5, 6], [1, 3, 4, 7]]] :=
  of_decide_eq_true checkedBatch1010.2.2.2.1

theorem checked1014 : fastSearch 7 9 [5, 0, 6, 2, 1, 3, 4, 7] = out1014 :=
  of_decide_eq_true checkedBatch1010.2.2.2.2

def out1015 : List Schedule := []

def out1016 : List Schedule := []

def out1017 : List Schedule := []

def out1018 : List Schedule := []

def out1019 : List Schedule := []

private theorem checkedBatch1015 :
    (decide (fastSearch 7 9 [5, 0, 2, 6, 3, 1, 4, 7] = out1015) = true) ∧
    (decide (fastSearch 7 9 [0, 5, 6, 2, 3, 1, 4, 7] = out1016) = true) ∧
    (decide (fastSearch 7 9 [5, 0, 2, 6, 1, 4, 3, 7] = out1017) = true) ∧
    (decide (fastSearch 7 9 [0, 5, 6, 2, 1, 4, 3, 7] = out1018) = true) ∧
    (decide (fastSearch 7 9 [0, 5, 2, 6, 4, 3, 1, 7] = out1019) = true) := by decide +kernel

theorem checked1015 : fastSearch 7 9 [5, 0, 2, 6, 3, 1, 4, 7] = out1015 :=
  of_decide_eq_true checkedBatch1015.1

theorem checked1016 : fastSearch 7 9 [0, 5, 6, 2, 3, 1, 4, 7] = out1016 :=
  of_decide_eq_true checkedBatch1015.2.1

theorem checked1017 : fastSearch 7 9 [5, 0, 2, 6, 1, 4, 3, 7] = out1017 :=
  of_decide_eq_true checkedBatch1015.2.2.1

theorem checked1018 : fastSearch 7 9 [0, 5, 6, 2, 1, 4, 3, 7] = out1018 :=
  of_decide_eq_true checkedBatch1015.2.2.2.1

theorem checked1019 : fastSearch 7 9 [0, 5, 2, 6, 4, 3, 1, 7] = out1019 :=
  of_decide_eq_true checkedBatch1015.2.2.2.2

end MarkedDeterminantCoverage7
