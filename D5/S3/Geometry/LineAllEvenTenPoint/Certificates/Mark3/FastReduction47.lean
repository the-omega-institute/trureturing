/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction47
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction47.checked940
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out940 : List Schedule := []

def out941 : List Schedule := []

def out942 : List Schedule := []

def out943 : List Schedule := []

def out944 : List Schedule := []

private theorem checkedBatch940 :
    (decide (fastSearch 3 9 [5, 1, 0, 3, 7, 2, 6, 4] = out940) = true) ∧
    (decide (fastSearch 3 9 [5, 1, 7, 3, 0, 2, 6, 4] = out941) = true) ∧
    (decide (fastSearch 3 9 [1, 5, 0, 3, 7, 6, 4, 2] = out942) = true) ∧
    (decide (fastSearch 3 9 [1, 5, 3, 0, 7, 6, 4, 2] = out943) = true) ∧
    (decide (fastSearch 3 9 [1, 5, 0, 7, 3, 6, 4, 2] = out944) = true) := by decide +kernel

theorem checked940 : fastSearch 3 9 [5, 1, 0, 3, 7, 2, 6, 4] = out940 :=
  of_decide_eq_true checkedBatch940.1

theorem checked941 : fastSearch 3 9 [5, 1, 7, 3, 0, 2, 6, 4] = out941 :=
  of_decide_eq_true checkedBatch940.2.1

theorem checked942 : fastSearch 3 9 [1, 5, 0, 3, 7, 6, 4, 2] = out942 :=
  of_decide_eq_true checkedBatch940.2.2.1

theorem checked943 : fastSearch 3 9 [1, 5, 3, 0, 7, 6, 4, 2] = out943 :=
  of_decide_eq_true checkedBatch940.2.2.2.1

theorem checked944 : fastSearch 3 9 [1, 5, 0, 7, 3, 6, 4, 2] = out944 :=
  of_decide_eq_true checkedBatch940.2.2.2.2

def out945 : List Schedule := []

def out946 : List Schedule := []

def out948 : List Schedule := []

def out949 : List Schedule := []

private theorem checkedBatch945 :
    (decide (fastSearch 3 9 [1, 5, 7, 3, 0, 6, 4, 2] = out945) = true) ∧
    (decide (fastSearch 3 9 [5, 1, 7, 3, 0, 6, 4, 2] = out946) = true) ∧
    (decide (fastNext 3 [1, 5, 0, 3, 7, 2, 4, 6] = [[[1], [5], [0, 3, 7], [2], [4], [6]],
      [[1, 5], [0], [3], [7], [2, 4], [6]],
      [[1, 5], [0, 3, 7], [2, 4], [6]],
      [[1, 5], [0], [3], [7], [2], [4, 6]],
      [[1, 5], [0, 3, 7], [2], [4, 6]],
      [[1], [5], [0], [3], [7], [2, 4, 6]],
      [[1], [5], [0, 3], [7], [2, 4, 6]],
      [[1], [5], [0], [3, 7], [2, 4, 6]],
      [[1], [5], [0, 3, 7], [2, 4, 6]],
      [[1, 5], [0, 3, 7], [2, 4, 6]]]) = true) ∧
    (decide (fastSearch 3 10 [1, 5, 0, 3, 2, 7, 6, 4] = out948) = true) ∧
    (decide (fastSearch 3 10 [1, 0, 5, 3, 7, 2, 6, 4] = out949) = true) := by decide +kernel

theorem checked945 : fastSearch 3 9 [1, 5, 7, 3, 0, 6, 4, 2] = out945 :=
  of_decide_eq_true checkedBatch945.1

theorem checked946 : fastSearch 3 9 [5, 1, 7, 3, 0, 6, 4, 2] = out946 :=
  of_decide_eq_true checkedBatch945.2.1

theorem next947 : fastNext 3 [1, 5, 0, 3, 7, 2, 4, 6] = [[[1], [5], [0, 3, 7], [2], [4], [6]], [[1, 5], [0], [3], [7], [2, 4], [6]], [[1, 5], [0, 3, 7], [2, 4], [6]], [[1, 5], [0], [3], [7], [2], [4, 6]], [[1, 5], [0, 3, 7], [2], [4, 6]], [[1], [5], [0], [3], [7], [2, 4, 6]], [[1], [5], [0, 3], [7], [2, 4, 6]], [[1], [5], [0], [3, 7], [2, 4, 6]], [[1], [5], [0, 3, 7], [2, 4, 6]], [[1, 5], [0, 3, 7], [2, 4, 6]]] :=
  of_decide_eq_true checkedBatch945.2.2.1

theorem checked948 : fastSearch 3 10 [1, 5, 0, 3, 2, 7, 6, 4] = out948 :=
  of_decide_eq_true checkedBatch945.2.2.2.1

theorem checked949 : fastSearch 3 10 [1, 0, 5, 3, 7, 2, 6, 4] = out949 :=
  of_decide_eq_true checkedBatch945.2.2.2.2

def out951 : List Schedule := [[[[5], [0, 7], [3], [1], [2, 4], [6]], [[5, 7], [0], [3], [1], [4], [2, 6]], [[7], [5], [0], [3], [1, 4, 6], [2]], [[7], [5], [0, 3, 6], [4], [1], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]], [[[5], [0], [7], [3], [1], [2, 4, 6]], [[5], [0, 7], [3], [1, 6], [4], [2]], [[5], [7], [0, 3, 6], [1], [4], [2]], [[5, 7], [6], [3], [0], [1, 4], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]], [[[5], [0], [7], [3], [1], [2, 4, 6]], [[5], [0, 7], [3], [1, 6], [4], [2]], [[5, 7], [0], [3], [6], [1, 4], [2]], [[7], [5], [0, 3, 6], [4], [1], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]], [[[5], [0], [7], [3], [1], [2, 4, 6]], [[5], [0, 7], [3], [1, 6], [4], [2]], [[5, 7], [0, 3, 6], [1, 4], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

def out952 : List Schedule := []

def out953 : List Schedule := []

def out954 : List Schedule := [[[[5], [0], [1, 3, 7], [6], [4], [2]], [[5], [0, 7], [3], [1, 6], [4], [2]], [[5], [7], [0, 3, 6], [1], [4], [2]], [[5, 7], [6], [3], [0], [1, 4], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]], [[[5], [0], [1, 3, 7], [6], [4], [2]], [[5], [0, 7], [3], [1, 6], [4], [2]], [[5, 7], [0], [3], [6], [1, 4], [2]], [[7], [5], [0, 3, 6], [4], [1], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]], [[[5], [0], [1, 3, 7], [6], [4], [2]], [[5], [0, 7], [3], [1, 6], [4], [2]], [[5, 7], [0, 3, 6], [1, 4], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

private theorem checkedBatch950 :
    (decide (fastNext 3 [1, 0, 5, 3, 2, 7, 4, 6] = [[[1], [0, 5], [3], [2, 7], [4], [6]],
      [[1], [0, 5], [3], [2], [7], [4, 6]],
      [[1], [0], [5], [3], [2, 7], [4, 6]]]) = true) ∧
    (decide (fastSearch 3 9 [5, 0, 7, 3, 1, 2, 4, 6] = out951) = true) ∧
    (decide (fastSearch 3 9 [5, 7, 3, 1, 0, 4, 2, 6] = out952) = true) ∧
    (decide (fastSearch 3 9 [5, 7, 3, 1, 0, 2, 6, 4] = out953) = true) ∧
    (decide (fastSearch 3 9 [5, 0, 1, 3, 7, 6, 4, 2] = out954) = true) := by decide +kernel

theorem next950 : fastNext 3 [1, 0, 5, 3, 2, 7, 4, 6] = [[[1], [0, 5], [3], [2, 7], [4], [6]], [[1], [0, 5], [3], [2], [7], [4, 6]], [[1], [0], [5], [3], [2, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch950.1

theorem checked951 : fastSearch 3 9 [5, 0, 7, 3, 1, 2, 4, 6] = out951 :=
  of_decide_eq_true checkedBatch950.2.1

theorem checked952 : fastSearch 3 9 [5, 7, 3, 1, 0, 4, 2, 6] = out952 :=
  of_decide_eq_true checkedBatch950.2.2.1

theorem checked953 : fastSearch 3 9 [5, 7, 3, 1, 0, 2, 6, 4] = out953 :=
  of_decide_eq_true checkedBatch950.2.2.2.1

theorem checked954 : fastSearch 3 9 [5, 0, 1, 3, 7, 6, 4, 2] = out954 :=
  of_decide_eq_true checkedBatch950.2.2.2.2

def out955 : List Schedule := []

def out956 : List Schedule := []

def out957 : List Schedule := [[[[5], [0, 1, 7], [3], [6], [4], [2]], [[5], [7], [1], [0, 3, 6], [4], [2]], [[5, 7], [1], [6], [3], [0, 4], [2]], [[7], [5], [1, 6], [3], [4], [0, 2]], [[7], [5], [6], [1, 3, 4], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [0, 1, 7], [3], [6], [4], [2]], [[5], [7], [1], [0, 3, 6], [4], [2]], [[5], [7], [1, 6], [3], [0, 4], [2]], [[5], [7], [6], [1, 3, 4], [0], [2]], [[5, 7], [6], [4], [3], [1], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [0, 1, 7], [3], [6], [4], [2]], [[5], [7], [1], [0, 3, 6], [4], [2]], [[5], [7], [1, 6], [3], [0, 4], [2]], [[5, 7], [6], [1], [3], [4], [0, 2]], [[7], [5], [6], [1, 3, 4], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [0, 1, 7], [3], [6], [4], [2]], [[5], [7], [1], [0, 3, 6], [4], [2]], [[5], [7], [1, 6], [3], [0, 4], [2]], [[5, 7], [6], [1, 3, 4], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

def out958 : List Schedule := [[[[5], [0, 7], [3], [1, 6], [4], [2]], [[5], [7], [0, 3, 6], [1], [4], [2]], [[5, 7], [6], [3], [0], [1, 4], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]], [[[5], [0, 7], [3], [1, 6], [4], [2]], [[5, 7], [0], [3], [6], [1, 4], [2]], [[7], [5], [0, 3, 6], [4], [1], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]], [[[5], [0, 7], [3], [1, 6], [4], [2]], [[5, 7], [0, 3, 6], [1, 4], [2]], [[7], [5, 6], [3], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

def out959 : List Schedule := []

private theorem checkedBatch955 :
    (decide (fastSearch 3 9 [5, 0, 3, 1, 7, 6, 4, 2] = out955) = true) ∧
    (decide (fastSearch 3 9 [5, 3, 1, 0, 7, 6, 4, 2] = out956) = true) ∧
    (decide (fastSearch 3 9 [5, 0, 1, 7, 3, 6, 4, 2] = out957) = true) ∧
    (decide (fastSearch 3 9 [5, 0, 7, 3, 1, 6, 4, 2] = out958) = true) ∧
    (decide (fastSearch 3 9 [5, 7, 3, 1, 0, 6, 4, 2] = out959) = true) := by decide +kernel

theorem checked955 : fastSearch 3 9 [5, 0, 3, 1, 7, 6, 4, 2] = out955 :=
  of_decide_eq_true checkedBatch955.1

theorem checked956 : fastSearch 3 9 [5, 3, 1, 0, 7, 6, 4, 2] = out956 :=
  of_decide_eq_true checkedBatch955.2.1

theorem checked957 : fastSearch 3 9 [5, 0, 1, 7, 3, 6, 4, 2] = out957 :=
  of_decide_eq_true checkedBatch955.2.2.1

theorem checked958 : fastSearch 3 9 [5, 0, 7, 3, 1, 6, 4, 2] = out958 :=
  of_decide_eq_true checkedBatch955.2.2.2.1

theorem checked959 : fastSearch 3 9 [5, 7, 3, 1, 0, 6, 4, 2] = out959 :=
  of_decide_eq_true checkedBatch955.2.2.2.2

end MarkedDeterminantCoverage3
