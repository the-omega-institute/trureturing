/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction47
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction47.checked940
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out940 : List Schedule := []

def out941 : List Schedule := []

def out943 : List Schedule := [[[[3], [0, 5, 7], [4], [1], [2], [6]], [[3], [7], [5], [0, 4], [1, 2, 6]], [[3, 7], [5], [4], [0, 6], [2], [1]], [[7], [3, 5], [4], [6], [0, 2], [1]], [[7], [5], [3, 4, 6], [2], [0], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]], [[[3], [0, 5], [7], [4], [1, 2], [6]], [[3], [5], [0, 7], [4], [2], [1, 6]], [[3, 5, 7], [0, 4], [2], [6], [1]], [[7], [5], [3], [4], [0, 2, 6], [1]], [[7], [5], [3, 4, 6], [2], [0], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]], [[[3], [0], [5, 7], [4], [1], [2, 6]], [[3], [0, 7], [5], [4], [1, 6], [2]], [[3, 7], [0, 5], [4], [6], [1], [2]], [[7], [3], [5], [0, 4, 6], [1], [2]], [[7], [3, 5, 6], [4], [0], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

def out944 : List Schedule := []

private theorem checkedBatch940 :
    (decide (fastSearch 4 10 [1, 3, 0, 5, 4, 7, 6, 2] = out940) = true) ∧
    (decide (fastSearch 4 10 [1, 0, 5, 3, 4, 7, 6, 2] = out941) = true) ∧
    (decide (fastNext 4 [1, 0, 3, 5, 4, 7, 2, 6] = [[[1], [0, 3, 5], [4], [7], [2], [6]],
      [[1], [0, 3, 5], [4, 7], [2], [6]],
      [[1], [0, 3], [5], [4], [7], [2, 6]],
      [[1], [0], [3, 5], [4], [7], [2, 6]]]) = true) ∧
    (decide (fastSearch 4 9 [3, 0, 5, 7, 4, 1, 2, 6] = out943) = true) ∧
    (decide (fastSearch 4 9 [3, 5, 0, 1, 4, 7, 6, 2] = out944) = true) := by decide +kernel

theorem checked940 : fastSearch 4 10 [1, 3, 0, 5, 4, 7, 6, 2] = out940 :=
  of_decide_eq_true checkedBatch940.1

theorem checked941 : fastSearch 4 10 [1, 0, 5, 3, 4, 7, 6, 2] = out941 :=
  of_decide_eq_true checkedBatch940.2.1

theorem next942 : fastNext 4 [1, 0, 3, 5, 4, 7, 2, 6] = [[[1], [0, 3, 5], [4], [7], [2], [6]], [[1], [0, 3, 5], [4, 7], [2], [6]], [[1], [0, 3], [5], [4], [7], [2, 6]], [[1], [0], [3, 5], [4], [7], [2, 6]]] :=
  of_decide_eq_true checkedBatch940.2.2.1

theorem checked943 : fastSearch 4 9 [3, 0, 5, 7, 4, 1, 2, 6] = out943 :=
  of_decide_eq_true checkedBatch940.2.2.2.1

theorem checked944 : fastSearch 4 9 [3, 5, 0, 1, 4, 7, 6, 2] = out944 :=
  of_decide_eq_true checkedBatch940.2.2.2.2

def out945 : List Schedule := []

def out947 : List Schedule := [[[[3], [0, 1, 5], [4], [7], [6], [2]], [[3], [5], [1], [0, 4, 7], [6], [2]], [[3], [5], [1, 7], [4], [0, 6], [2]], [[3, 5, 7], [1, 4], [6], [0], [2]], [[7], [5], [3], [4], [1, 6], [0, 2]], [[7], [5], [3, 4, 6], [1], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

def out948 : List Schedule := [[[[0], [3], [5], [1, 4, 7], [6], [2]], [[0, 3], [5, 7], [4], [1], [6], [2]], [[3], [0, 7], [5], [4], [1, 6], [2]], [[3, 7], [0, 5], [4], [6], [1], [2]], [[7], [3], [5], [0, 4, 6], [1], [2]], [[7], [3, 5, 6], [4], [0], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]], [[[0], [3], [5], [1, 4, 7], [6], [2]], [[0, 3], [5], [7], [4], [1, 6], [2]], [[3], [0, 5, 7], [4, 6], [1], [2]], [[3, 7], [5], [0, 6], [4], [1], [2]], [[7], [3, 5, 6], [0, 4], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

def out949 : List Schedule := []

private theorem checkedBatch945 :
    (decide (fastSearch 4 9 [3, 5, 0, 7, 4, 1, 6, 2] = out945) = true) ∧
    (decide (fastNext 4 [3, 0, 5, 1, 4, 7, 2, 6] = [[[3], [0], [5], [1, 4, 7], [2], [6]],
      [[3], [0, 5], [1], [4], [7], [2, 6]],
      [[3], [0, 5], [1, 4, 7], [2, 6]]]) = true) ∧
    (decide (fastSearch 4 10 [3, 0, 1, 5, 4, 7, 6, 2] = out947) = true) ∧
    (decide (fastSearch 4 10 [0, 3, 5, 1, 4, 7, 6, 2] = out948) = true) ∧
    (decide (fastSearch 4 10 [3, 0, 5, 1, 7, 4, 6, 2] = out949) = true) := by decide +kernel

theorem checked945 : fastSearch 4 9 [3, 5, 0, 7, 4, 1, 6, 2] = out945 :=
  of_decide_eq_true checkedBatch945.1

theorem next946 : fastNext 4 [3, 0, 5, 1, 4, 7, 2, 6] = [[[3], [0], [5], [1, 4, 7], [2], [6]], [[3], [0, 5], [1], [4], [7], [2, 6]], [[3], [0, 5], [1, 4, 7], [2, 6]]] :=
  of_decide_eq_true checkedBatch945.2.1

theorem checked947 : fastSearch 4 10 [3, 0, 1, 5, 4, 7, 6, 2] = out947 :=
  of_decide_eq_true checkedBatch945.2.2.1

theorem checked948 : fastSearch 4 10 [0, 3, 5, 1, 4, 7, 6, 2] = out948 :=
  of_decide_eq_true checkedBatch945.2.2.2.1

theorem checked949 : fastSearch 4 10 [3, 0, 5, 1, 7, 4, 6, 2] = out949 :=
  of_decide_eq_true checkedBatch945.2.2.2.2

def out951 : List Schedule := [[[[5], [1], [0, 3], [4], [7], [2, 6]], [[5], [1], [3], [0, 4, 7], [6], [2]], [[5], [1], [3, 7], [4], [0, 6], [2]], [[5], [1, 7], [3], [4], [6], [0, 2]], [[5, 7], [1, 3, 4, 6], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [1], [0, 3, 4, 7], [2, 6]], [[5], [1, 7], [4], [3], [0, 6], [2]], [[5, 7], [1], [4], [3, 6], [0], [2]], [[7], [5], [1, 4, 6], [3], [0], [2]], [[7], [5], [6], [4], [1, 3], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[5], [1], [0, 3, 4, 7], [2, 6]], [[5], [1, 7], [4], [3], [0, 6], [2]], [[5], [7], [1], [4], [3, 6], [0, 2]], [[5], [7], [1, 4, 6], [3], [2], [0]], [[5, 7], [6], [4], [1, 3], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

def out952 : List Schedule := [[[[5], [1], [0], [4], [3, 7], [2, 6]], [[5], [1], [0, 4, 7], [3], [6], [2]], [[5], [1], [7], [4], [0, 3, 6], [2]], [[5], [1, 7], [4], [6], [3], [0, 2]], [[5], [7], [1, 4, 6], [3], [2], [0]], [[5, 7], [6], [4], [1, 3], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

def out953 : List Schedule := []

def out954 : List Schedule := []

private theorem checkedBatch950 :
    (decide (fastNext 4 [0, 3, 1, 5, 4, 7, 2, 6] = [[[0, 3], [1, 5], [4], [7], [2], [6]],
      [[0, 3], [1], [5], [4], [7], [2, 6]],
      [[0], [3], [1, 5], [4], [7], [2, 6]],
      [[0, 3], [1, 5], [4, 7], [2, 6]]]) = true) ∧
    (decide (fastSearch 4 10 [5, 1, 0, 3, 4, 7, 2, 6] = out951) = true) ∧
    (decide (fastSearch 4 10 [5, 1, 0, 4, 3, 7, 2, 6] = out952) = true) ∧
    (decide (fastSearch 4 10 [5, 1, 0, 3, 7, 4, 2, 6] = out953) = true) ∧
    (decide (fastSearch 4 10 [0, 1, 5, 7, 4, 3, 2, 6] = out954) = true) := by decide +kernel

theorem next950 : fastNext 4 [0, 3, 1, 5, 4, 7, 2, 6] = [[[0, 3], [1, 5], [4], [7], [2], [6]], [[0, 3], [1], [5], [4], [7], [2, 6]], [[0], [3], [1, 5], [4], [7], [2, 6]], [[0, 3], [1, 5], [4, 7], [2, 6]]] :=
  of_decide_eq_true checkedBatch950.1

theorem checked951 : fastSearch 4 10 [5, 1, 0, 3, 4, 7, 2, 6] = out951 :=
  of_decide_eq_true checkedBatch950.2.1

theorem checked952 : fastSearch 4 10 [5, 1, 0, 4, 3, 7, 2, 6] = out952 :=
  of_decide_eq_true checkedBatch950.2.2.1

theorem checked953 : fastSearch 4 10 [5, 1, 0, 3, 7, 4, 2, 6] = out953 :=
  of_decide_eq_true checkedBatch950.2.2.2.1

theorem checked954 : fastSearch 4 10 [0, 1, 5, 7, 4, 3, 2, 6] = out954 :=
  of_decide_eq_true checkedBatch950.2.2.2.2

def out955 : List Schedule := []

def out956 : List Schedule := [[[[0, 5], [1, 3, 4, 7], [6], [2]], [[5], [0, 7], [4], [3], [1, 6], [2]], [[5, 7], [0], [4], [3, 6], [1], [2]], [[7], [5], [0, 4, 6], [3], [1], [2]], [[7], [5, 6], [4], [0, 3], [1], [2]], [[7], [6], [5], [4], [3], [0, 1, 2]]]]

def out957 : List Schedule := []

def out958 : List Schedule := []

def out959 : List Schedule := []

private theorem checkedBatch955 :
    (decide (fastSearch 4 10 [5, 1, 0, 7, 4, 3, 2, 6] = out955) = true) ∧
    (decide (fastSearch 4 10 [0, 5, 1, 3, 4, 7, 6, 2] = out956) = true) ∧
    (decide (fastSearch 4 10 [1, 0, 5, 7, 4, 3, 6, 2] = out957) = true) ∧
    (decide (fastSearch 4 10 [0, 5, 1, 7, 4, 3, 6, 2] = out958) = true) ∧
    (decide (fastSearch 4 10 [5, 1, 0, 7, 4, 3, 6, 2] = out959) = true) := by decide +kernel

theorem checked955 : fastSearch 4 10 [5, 1, 0, 7, 4, 3, 2, 6] = out955 :=
  of_decide_eq_true checkedBatch955.1

theorem checked956 : fastSearch 4 10 [0, 5, 1, 3, 4, 7, 6, 2] = out956 :=
  of_decide_eq_true checkedBatch955.2.1

theorem checked957 : fastSearch 4 10 [1, 0, 5, 7, 4, 3, 6, 2] = out957 :=
  of_decide_eq_true checkedBatch955.2.2.1

theorem checked958 : fastSearch 4 10 [0, 5, 1, 7, 4, 3, 6, 2] = out958 :=
  of_decide_eq_true checkedBatch955.2.2.2.1

theorem checked959 : fastSearch 4 10 [5, 1, 0, 7, 4, 3, 6, 2] = out959 :=
  of_decide_eq_true checkedBatch955.2.2.2.2

end MarkedDeterminantCoverage4
