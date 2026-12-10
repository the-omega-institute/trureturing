/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction47
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction47.checked940
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out940 : List Schedule := []

def out941 : List Schedule := []

def out942 : List Schedule := []

def out943 : List Schedule := []

def out944 : List Schedule := []

private theorem checkedBatch940 :
    (decide (fastSearch 0 12 [1, 0, 3, 6, 4, 2, 5, 7] = out940) = true) ∧
    (decide (fastSearch 0 12 [3, 1, 0, 6, 4, 2, 5, 7] = out941) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 4, 2, 1, 6, 7, 5] = out942) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 1, 6, 4, 2, 7, 5] = out943) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 6, 4, 2, 1, 7, 5] = out944) = true) := by decide +kernel

theorem checked940 : fastSearch 0 12 [1, 0, 3, 6, 4, 2, 5, 7] = out940 :=
  of_decide_eq_true checkedBatch940.1

theorem checked941 : fastSearch 0 12 [3, 1, 0, 6, 4, 2, 5, 7] = out941 :=
  of_decide_eq_true checkedBatch940.2.1

theorem checked942 : fastSearch 0 11 [3, 0, 4, 2, 1, 6, 7, 5] = out942 :=
  of_decide_eq_true checkedBatch940.2.2.1

theorem checked943 : fastSearch 0 11 [3, 0, 1, 6, 4, 2, 7, 5] = out943 :=
  of_decide_eq_true checkedBatch940.2.2.2.1

theorem checked944 : fastSearch 0 11 [3, 0, 6, 4, 2, 1, 7, 5] = out944 :=
  of_decide_eq_true checkedBatch940.2.2.2.2

def out945 : List Schedule := []

def out946 : List Schedule := []

def out947 : List Schedule := []

def out948 : List Schedule := []

def out949 : List Schedule := []

private theorem checkedBatch945 :
    (decide (fastSearch 0 11 [0, 3, 1, 4, 2, 7, 6, 5] = out945) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 1, 2, 7, 6, 4, 5] = out946) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 1, 2, 7, 6, 4, 5] = out947) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 1, 7, 6, 4, 2, 5] = out948) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 7, 6, 4, 2, 1, 5] = out949) = true) := by decide +kernel

theorem checked945 : fastSearch 0 11 [0, 3, 1, 4, 2, 7, 6, 5] = out945 :=
  of_decide_eq_true checkedBatch945.1

theorem checked946 : fastSearch 0 11 [0, 3, 1, 2, 7, 6, 4, 5] = out946 :=
  of_decide_eq_true checkedBatch945.2.1

theorem checked947 : fastSearch 0 11 [3, 0, 1, 2, 7, 6, 4, 5] = out947 :=
  of_decide_eq_true checkedBatch945.2.2.1

theorem checked948 : fastSearch 0 11 [3, 0, 1, 7, 6, 4, 2, 5] = out948 :=
  of_decide_eq_true checkedBatch945.2.2.2.1

theorem checked949 : fastSearch 0 11 [0, 3, 7, 6, 4, 2, 1, 5] = out949 :=
  of_decide_eq_true checkedBatch945.2.2.2.2

def out950 : List Schedule := []

def out952 : List Schedule := []

def out953 : List Schedule := []

def out954 : List Schedule := []

private theorem checkedBatch950 :
    (decide (fastSearch 0 11 [3, 0, 7, 6, 4, 2, 1, 5] = out950) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 2, 4, 6, 7, 5] = [[[0], [3], [1, 2, 4], [6], [7], [5]],
      [[0, 3], [1, 2, 4], [6], [7], [5]],
      [[0], [3], [1, 2], [4, 6], [7], [5]],
      [[0], [3], [1], [2, 4, 6], [7], [5]],
      [[0, 3], [1], [2, 4, 6], [7], [5]],
      [[0, 3], [1, 2, 4, 6], [7], [5]],
      [[0], [3], [1, 2], [4], [6, 7], [5]],
      [[0], [3], [1], [2, 4], [6, 7], [5]],
      [[0], [3], [1], [2], [4, 6, 7], [5]],
      [[0, 3], [1], [2], [4, 6, 7], [5]],
      [[0, 3], [1], [2, 4, 6, 7], [5]],
      [[0], [3], [1, 2, 4, 6, 7], [5]],
      [[0, 3], [1, 2, 4, 6, 7], [5]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 1, 6, 3, 2, 7, 5] = out952) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 1, 3, 6, 7, 2, 5] = out953) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 4, 6, 3, 7, 2, 5] = out954) = true) := by decide +kernel

theorem checked950 : fastSearch 0 11 [3, 0, 7, 6, 4, 2, 1, 5] = out950 :=
  of_decide_eq_true checkedBatch950.1

theorem next951 : fastNext 0 [0, 3, 1, 2, 4, 6, 7, 5] = [[[0], [3], [1, 2, 4], [6], [7], [5]], [[0, 3], [1, 2, 4], [6], [7], [5]], [[0], [3], [1, 2], [4, 6], [7], [5]], [[0], [3], [1], [2, 4, 6], [7], [5]], [[0, 3], [1], [2, 4, 6], [7], [5]], [[0, 3], [1, 2, 4, 6], [7], [5]], [[0], [3], [1, 2], [4], [6, 7], [5]], [[0], [3], [1], [2, 4], [6, 7], [5]], [[0], [3], [1], [2], [4, 6, 7], [5]], [[0, 3], [1], [2], [4, 6, 7], [5]], [[0, 3], [1], [2, 4, 6, 7], [5]], [[0], [3], [1, 2, 4, 6, 7], [5]], [[0, 3], [1, 2, 4, 6, 7], [5]]] :=
  of_decide_eq_true checkedBatch950.2.1

theorem checked952 : fastSearch 0 10 [0, 4, 1, 6, 3, 2, 7, 5] = out952 :=
  of_decide_eq_true checkedBatch950.2.2.1

theorem checked953 : fastSearch 0 10 [0, 4, 1, 3, 6, 7, 2, 5] = out953 :=
  of_decide_eq_true checkedBatch950.2.2.2.1

theorem checked954 : fastSearch 0 10 [0, 1, 4, 6, 3, 7, 2, 5] = out954 :=
  of_decide_eq_true checkedBatch950.2.2.2.2

def out955 : List Schedule := []

def out957 : List Schedule := []

def out958 : List Schedule := []

def out959 : List Schedule := []

private theorem checkedBatch955 :
    (decide (fastSearch 0 10 [4, 1, 0, 6, 3, 7, 2, 5] = out955) = true) ∧
    (decide (fastNext 0 [0, 1, 4, 3, 6, 2, 7, 5] = [[[0], [1, 4], [3, 6], [2], [7], [5]],
      [[0], [1, 4], [3], [6], [2, 7], [5]],
      [[0], [1], [4], [3, 6], [2, 7], [5]],
      [[0, 1, 4], [3, 6], [2, 7], [5]]]) = true) ∧
    (decide (fastSearch 0 11 [4, 3, 1, 0, 6, 2, 7, 5] = out957) = true) ∧
    (decide (fastSearch 0 11 [0, 1, 4, 3, 2, 7, 6, 5] = out958) = true) ∧
    (decide (fastSearch 0 11 [4, 3, 1, 0, 2, 7, 6, 5] = out959) = true) := by decide +kernel

theorem checked955 : fastSearch 0 10 [4, 1, 0, 6, 3, 7, 2, 5] = out955 :=
  of_decide_eq_true checkedBatch955.1

theorem next956 : fastNext 0 [0, 1, 4, 3, 6, 2, 7, 5] = [[[0], [1, 4], [3, 6], [2], [7], [5]], [[0], [1, 4], [3], [6], [2, 7], [5]], [[0], [1], [4], [3, 6], [2, 7], [5]], [[0, 1, 4], [3, 6], [2, 7], [5]]] :=
  of_decide_eq_true checkedBatch955.2.1

theorem checked957 : fastSearch 0 11 [4, 3, 1, 0, 6, 2, 7, 5] = out957 :=
  of_decide_eq_true checkedBatch955.2.2.1

theorem checked958 : fastSearch 0 11 [0, 1, 4, 3, 2, 7, 6, 5] = out958 :=
  of_decide_eq_true checkedBatch955.2.2.2.1

theorem checked959 : fastSearch 0 11 [4, 3, 1, 0, 2, 7, 6, 5] = out959 :=
  of_decide_eq_true checkedBatch955.2.2.2.2

end MarkedDeterminantCoverage0
