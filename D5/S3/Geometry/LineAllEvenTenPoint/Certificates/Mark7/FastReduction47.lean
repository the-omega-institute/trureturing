/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction47
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction47.checked940
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out940 : List Schedule := []

def out941 : List Schedule := []

def out942 : List Schedule := []

def out943 : List Schedule := []

private theorem checkedBatch940 :
    (decide (fastSearch 7 9 [5, 2, 1, 0, 6, 7, 4, 3] = out940) = true) ∧
    (decide (fastSearch 7 9 [5, 2, 0, 6, 1, 7, 4, 3] = out941) = true) ∧
    (decide (fastSearch 7 9 [2, 5, 6, 1, 0, 7, 4, 3] = out942) = true) ∧
    (decide (fastSearch 7 9 [5, 2, 6, 1, 0, 7, 4, 3] = out943) = true) ∧
    (decide (fastNext 7 [2, 5, 0, 1, 6, 3, 4, 7] = [[[2, 5], [0, 1], [6], [3], [4], [7]],
      [[2, 5], [0], [1, 6], [3], [4], [7]],
      [[2], [5], [0, 1, 6], [3], [4], [7]],
      [[2, 5], [0], [1], [6], [3, 4], [7]],
      [[2], [5], [0, 1], [6], [3, 4], [7]],
      [[2], [5], [0], [1, 6], [3, 4], [7]],
      [[2, 5], [0, 1, 6], [3, 4], [7]],
      [[2], [5], [0, 1, 6], [3], [4, 7]],
      [[2, 5], [0, 1], [6], [3, 4, 7]],
      [[2, 5], [0], [1, 6], [3, 4, 7]],
      [[2], [5], [0, 1, 6], [3, 4, 7]],
      [[2, 5], [0, 1, 6], [3, 4, 7]]]) = true) := by decide +kernel

theorem checked940 : fastSearch 7 9 [5, 2, 1, 0, 6, 7, 4, 3] = out940 :=
  of_decide_eq_true checkedBatch940.1

theorem checked941 : fastSearch 7 9 [5, 2, 0, 6, 1, 7, 4, 3] = out941 :=
  of_decide_eq_true checkedBatch940.2.1

theorem checked942 : fastSearch 7 9 [2, 5, 6, 1, 0, 7, 4, 3] = out942 :=
  of_decide_eq_true checkedBatch940.2.2.1

theorem checked943 : fastSearch 7 9 [5, 2, 6, 1, 0, 7, 4, 3] = out943 :=
  of_decide_eq_true checkedBatch940.2.2.2.1

theorem next944 : fastNext 7 [2, 5, 0, 1, 6, 3, 4, 7] = [[[2, 5], [0, 1], [6], [3], [4], [7]], [[2, 5], [0], [1, 6], [3], [4], [7]], [[2], [5], [0, 1, 6], [3], [4], [7]], [[2, 5], [0], [1], [6], [3, 4], [7]], [[2], [5], [0, 1], [6], [3, 4], [7]], [[2], [5], [0], [1, 6], [3, 4], [7]], [[2, 5], [0, 1, 6], [3, 4], [7]], [[2], [5], [0, 1, 6], [3], [4, 7]], [[2, 5], [0, 1], [6], [3, 4, 7]], [[2, 5], [0], [1, 6], [3, 4, 7]], [[2], [5], [0, 1, 6], [3, 4, 7]], [[2, 5], [0, 1, 6], [3, 4, 7]]] :=
  of_decide_eq_true checkedBatch940.2.2.2.2

def out945 : List Schedule := []

def out946 : List Schedule := []

def out948 : List Schedule := []

def out949 : List Schedule := []

private theorem checkedBatch945 :
    (decide (fastSearch 7 10 [2, 0, 5, 6, 3, 1, 4, 7] = out945) = true) ∧
    (decide (fastSearch 7 10 [2, 0, 5, 6, 3, 1, 7, 4] = out946) = true) ∧
    (decide (fastNext 7 [2, 0, 5, 1, 3, 6, 4, 7] = [[[2], [0, 5], [1, 3], [6], [4], [7]],
      [[2], [0, 5], [1], [3, 6], [4], [7]],
      [[2], [0], [5], [1, 3, 6], [4], [7]],
      [[2], [0], [5], [1, 3, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 1, 5, 6, 4, 3, 7] = out948) = true) ∧
    (decide (fastSearch 7 11 [2, 5, 1, 0, 6, 4, 3, 7] = out949) = true) := by decide +kernel

theorem checked945 : fastSearch 7 10 [2, 0, 5, 6, 3, 1, 4, 7] = out945 :=
  of_decide_eq_true checkedBatch945.1

theorem checked946 : fastSearch 7 10 [2, 0, 5, 6, 3, 1, 7, 4] = out946 :=
  of_decide_eq_true checkedBatch945.2.1

theorem next947 : fastNext 7 [2, 0, 5, 1, 3, 6, 4, 7] = [[[2], [0, 5], [1, 3], [6], [4], [7]], [[2], [0, 5], [1], [3, 6], [4], [7]], [[2], [0], [5], [1, 3, 6], [4], [7]], [[2], [0], [5], [1, 3, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch945.2.2.1

theorem checked948 : fastSearch 7 11 [2, 0, 1, 5, 6, 4, 3, 7] = out948 :=
  of_decide_eq_true checkedBatch945.2.2.2.1

theorem checked949 : fastSearch 7 11 [2, 5, 1, 0, 6, 4, 3, 7] = out949 :=
  of_decide_eq_true checkedBatch945.2.2.2.2

def out950 : List Schedule := []

def out951 : List Schedule := []

def out952 : List Schedule := []

def out953 : List Schedule := []

private theorem checkedBatch950 :
    (decide (fastSearch 7 11 [2, 5, 1, 0, 3, 4, 7, 6] = out950) = true) ∧
    (decide (fastSearch 7 11 [2, 5, 1, 0, 3, 7, 6, 4] = out951) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 5, 1, 7, 6, 4, 3] = out952) = true) ∧
    (decide (fastSearch 7 11 [2, 5, 1, 0, 7, 6, 4, 3] = out953) = true) ∧
    (decide (fastNext 7 [2, 0, 1, 5, 3, 4, 6, 7] = [[[2], [0, 1, 5], [3], [4], [6], [7]],
      [[2], [0, 1], [5], [3, 4], [6], [7]],
      [[2], [0], [1, 5], [3, 4], [6], [7]],
      [[2], [0, 1], [5], [3], [4, 6], [7]],
      [[2], [0], [1, 5], [3], [4, 6], [7]],
      [[2], [0], [1], [5], [3, 4, 6], [7]],
      [[2], [0, 1, 5], [3, 4, 6], [7]],
      [[2], [0, 1, 5], [3], [4], [6, 7]],
      [[2], [0, 1, 5], [3], [4, 6, 7]],
      [[2], [0, 1], [5], [3, 4, 6, 7]],
      [[2], [0], [1, 5], [3, 4, 6, 7]],
      [[2], [0, 1, 5], [3, 4, 6, 7]]]) = true) := by decide +kernel

theorem checked950 : fastSearch 7 11 [2, 5, 1, 0, 3, 4, 7, 6] = out950 :=
  of_decide_eq_true checkedBatch950.1

theorem checked951 : fastSearch 7 11 [2, 5, 1, 0, 3, 7, 6, 4] = out951 :=
  of_decide_eq_true checkedBatch950.2.1

theorem checked952 : fastSearch 7 11 [2, 0, 5, 1, 7, 6, 4, 3] = out952 :=
  of_decide_eq_true checkedBatch950.2.2.1

theorem checked953 : fastSearch 7 11 [2, 5, 1, 0, 7, 6, 4, 3] = out953 :=
  of_decide_eq_true checkedBatch950.2.2.2.1

theorem next954 : fastNext 7 [2, 0, 1, 5, 3, 4, 6, 7] = [[[2], [0, 1, 5], [3], [4], [6], [7]], [[2], [0, 1], [5], [3, 4], [6], [7]], [[2], [0], [1, 5], [3, 4], [6], [7]], [[2], [0, 1], [5], [3], [4, 6], [7]], [[2], [0], [1, 5], [3], [4, 6], [7]], [[2], [0], [1], [5], [3, 4, 6], [7]], [[2], [0, 1, 5], [3, 4, 6], [7]], [[2], [0, 1, 5], [3], [4], [6, 7]], [[2], [0, 1, 5], [3], [4, 6, 7]], [[2], [0, 1], [5], [3, 4, 6, 7]], [[2], [0], [1, 5], [3, 4, 6, 7]], [[2], [0, 1, 5], [3, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch950.2.2.2.2

def out955 : List Schedule := []

def out956 : List Schedule := []

def out957 : List Schedule := []

def out958 : List Schedule := []

def out959 : List Schedule := []

private theorem checkedBatch955 :
    (decide (fastSearch 7 11 [5, 2, 0, 3, 1, 4, 6, 7] = out955) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 5, 3, 4, 1, 6, 7] = out956) = true) ∧
    (decide (fastSearch 7 11 [0, 5, 2, 3, 4, 1, 6, 7] = out957) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 5, 3, 1, 6, 4, 7] = out958) = true) ∧
    (decide (fastSearch 7 11 [0, 5, 2, 3, 1, 6, 4, 7] = out959) = true) := by decide +kernel

theorem checked955 : fastSearch 7 11 [5, 2, 0, 3, 1, 4, 6, 7] = out955 :=
  of_decide_eq_true checkedBatch955.1

theorem checked956 : fastSearch 7 11 [2, 0, 5, 3, 4, 1, 6, 7] = out956 :=
  of_decide_eq_true checkedBatch955.2.1

theorem checked957 : fastSearch 7 11 [0, 5, 2, 3, 4, 1, 6, 7] = out957 :=
  of_decide_eq_true checkedBatch955.2.2.1

theorem checked958 : fastSearch 7 11 [2, 0, 5, 3, 1, 6, 4, 7] = out958 :=
  of_decide_eq_true checkedBatch955.2.2.2.1

theorem checked959 : fastSearch 7 11 [0, 5, 2, 3, 1, 6, 4, 7] = out959 :=
  of_decide_eq_true checkedBatch955.2.2.2.2

end MarkedDeterminantCoverage7
