/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction6
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction6.next120
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out121 : List Schedule := []

def out122 : List Schedule := []

def out123 : List Schedule := []

def out124 : List Schedule := []

private theorem checkedBatch120 :
    (decide (fastNext 6 [1, 4, 2, 0, 3, 5, 6, 7] = [[[1, 4], [2], [0, 3], [5], [6], [7]],
      [[1, 4], [2], [0], [3, 5], [6], [7]],
      [[1], [4], [2], [0, 3, 5], [6], [7]],
      [[1, 4], [2], [0, 3, 5, 6], [7]],
      [[1], [4], [2], [0, 3, 5], [6, 7]],
      [[1], [4], [2], [0], [3], [5, 6, 7]],
      [[1, 4], [2], [0, 3], [5, 6, 7]],
      [[1, 4], [2], [0], [3, 5, 6, 7]],
      [[1], [4], [2], [0, 3, 5, 6, 7]],
      [[1, 4], [2], [0, 3, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 11 [2, 1, 4, 0, 5, 3, 6, 7] = out121) = true) ∧
    (decide (fastSearch 6 11 [2, 1, 0, 5, 4, 3, 6, 7] = out122) = true) ∧
    (decide (fastSearch 6 11 [1, 2, 5, 4, 0, 3, 6, 7] = out123) = true) ∧
    (decide (fastSearch 6 11 [1, 2, 5, 4, 0, 6, 3, 7] = out124) = true) := by decide +kernel

theorem next120 : fastNext 6 [1, 4, 2, 0, 3, 5, 6, 7] = [[[1, 4], [2], [0, 3], [5], [6], [7]], [[1, 4], [2], [0], [3, 5], [6], [7]], [[1], [4], [2], [0, 3, 5], [6], [7]], [[1, 4], [2], [0, 3, 5, 6], [7]], [[1], [4], [2], [0, 3, 5], [6, 7]], [[1], [4], [2], [0], [3], [5, 6, 7]], [[1, 4], [2], [0, 3], [5, 6, 7]], [[1, 4], [2], [0], [3, 5, 6, 7]], [[1], [4], [2], [0, 3, 5, 6, 7]], [[1, 4], [2], [0, 3, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch120.1

theorem checked121 : fastSearch 6 11 [2, 1, 4, 0, 5, 3, 6, 7] = out121 :=
  of_decide_eq_true checkedBatch120.2.1

theorem checked122 : fastSearch 6 11 [2, 1, 0, 5, 4, 3, 6, 7] = out122 :=
  of_decide_eq_true checkedBatch120.2.2.1

theorem checked123 : fastSearch 6 11 [1, 2, 5, 4, 0, 3, 6, 7] = out123 :=
  of_decide_eq_true checkedBatch120.2.2.2.1

theorem checked124 : fastSearch 6 11 [1, 2, 5, 4, 0, 6, 3, 7] = out124 :=
  of_decide_eq_true checkedBatch120.2.2.2.2

def out125 : List Schedule := []

def out126 : List Schedule := []

def out127 : List Schedule := []

def out128 : List Schedule := []

def out129 : List Schedule := []

private theorem checkedBatch125 :
    (decide (fastSearch 6 10 [5, 2, 1, 4, 0, 3, 7, 6] = out125) = true) ∧
    (decide (fastSearch 6 10 [2, 1, 5, 4, 3, 0, 7, 6] = out126) = true) ∧
    (decide (fastSearch 6 10 [1, 5, 2, 4, 3, 0, 7, 6] = out127) = true) ∧
    (decide (fastSearch 6 10 [2, 1, 5, 4, 0, 7, 3, 6] = out128) = true) ∧
    (decide (fastSearch 6 10 [1, 5, 2, 4, 0, 7, 3, 6] = out129) = true) := by decide +kernel

theorem checked125 : fastSearch 6 10 [5, 2, 1, 4, 0, 3, 7, 6] = out125 :=
  of_decide_eq_true checkedBatch125.1

theorem checked126 : fastSearch 6 10 [2, 1, 5, 4, 3, 0, 7, 6] = out126 :=
  of_decide_eq_true checkedBatch125.2.1

theorem checked127 : fastSearch 6 10 [1, 5, 2, 4, 3, 0, 7, 6] = out127 :=
  of_decide_eq_true checkedBatch125.2.2.1

theorem checked128 : fastSearch 6 10 [2, 1, 5, 4, 0, 7, 3, 6] = out128 :=
  of_decide_eq_true checkedBatch125.2.2.2.1

theorem checked129 : fastSearch 6 10 [1, 5, 2, 4, 0, 7, 3, 6] = out129 :=
  of_decide_eq_true checkedBatch125.2.2.2.2

def out130 : List Schedule := []

def out131 : List Schedule := []

def out133 : List Schedule := []

def out134 : List Schedule := []

private theorem checkedBatch130 :
    (decide (fastSearch 6 10 [1, 2, 5, 4, 7, 3, 0, 6] = out130) = true) ∧
    (decide (fastSearch 6 10 [5, 2, 1, 4, 7, 3, 0, 6] = out131) = true) ∧
    (decide (fastNext 6 [1, 2, 5, 4, 0, 3, 7, 6] = [[[1, 2, 5], [4], [0], [3], [7], [6]],
      [[1, 2], [5], [4], [0, 3], [7], [6]],
      [[1], [2, 5], [4], [0, 3], [7], [6]],
      [[1, 2], [5], [4], [0], [3, 7], [6]],
      [[1], [2, 5], [4], [0], [3, 7], [6]],
      [[1], [2], [5], [4], [0, 3, 7], [6]],
      [[1, 2, 5], [4], [0, 3, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 11 [1, 2, 0, 4, 5, 7, 6, 3] = out133) = true) ∧
    (decide (fastSearch 6 11 [2, 1, 4, 0, 5, 7, 6, 3] = out134) = true) := by decide +kernel

theorem checked130 : fastSearch 6 10 [1, 2, 5, 4, 7, 3, 0, 6] = out130 :=
  of_decide_eq_true checkedBatch130.1

theorem checked131 : fastSearch 6 10 [5, 2, 1, 4, 7, 3, 0, 6] = out131 :=
  of_decide_eq_true checkedBatch130.2.1

theorem next132 : fastNext 6 [1, 2, 5, 4, 0, 3, 7, 6] = [[[1, 2, 5], [4], [0], [3], [7], [6]], [[1, 2], [5], [4], [0, 3], [7], [6]], [[1], [2, 5], [4], [0, 3], [7], [6]], [[1, 2], [5], [4], [0], [3, 7], [6]], [[1], [2, 5], [4], [0], [3, 7], [6]], [[1], [2], [5], [4], [0, 3, 7], [6]], [[1, 2, 5], [4], [0, 3, 7], [6]]] :=
  of_decide_eq_true checkedBatch130.2.2.1

theorem checked133 : fastSearch 6 11 [1, 2, 0, 4, 5, 7, 6, 3] = out133 :=
  of_decide_eq_true checkedBatch130.2.2.2.1

theorem checked134 : fastSearch 6 11 [2, 1, 4, 0, 5, 7, 6, 3] = out134 :=
  of_decide_eq_true checkedBatch130.2.2.2.2

def out135 : List Schedule := []

def out136 : List Schedule := []

def out137 : List Schedule := []

def out139 : List Schedule := []

private theorem checkedBatch135 :
    (decide (fastSearch 6 11 [2, 1, 0, 5, 4, 7, 6, 3] = out135) = true) ∧
    (decide (fastSearch 6 11 [1, 2, 5, 4, 0, 7, 6, 3] = out136) = true) ∧
    (decide (fastSearch 6 11 [2, 1, 5, 4, 0, 7, 6, 3] = out137) = true) ∧
    (decide (fastNext 6 [1, 2, 0, 4, 5, 3, 6, 7] = [[[1, 2], [0, 4], [5], [3], [6], [7]],
      [[1, 2], [0], [4, 5], [3], [6], [7]],
      [[1], [2], [0, 4, 5], [3], [6], [7]],
      [[1], [2], [0, 4, 5], [3, 6], [7]],
      [[1], [2], [0, 4, 5], [3], [6, 7]],
      [[1], [2], [0], [4], [5], [3, 6, 7]],
      [[1, 2], [0, 4], [5], [3, 6, 7]],
      [[1, 2], [0], [4, 5], [3, 6, 7]],
      [[1], [2], [0, 4, 5], [3, 6, 7]],
      [[1, 2], [0, 4, 5], [3, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 10 [4, 1, 5, 0, 2, 3, 6, 7] = out139) = true) := by decide +kernel

theorem checked135 : fastSearch 6 11 [2, 1, 0, 5, 4, 7, 6, 3] = out135 :=
  of_decide_eq_true checkedBatch135.1

theorem checked136 : fastSearch 6 11 [1, 2, 5, 4, 0, 7, 6, 3] = out136 :=
  of_decide_eq_true checkedBatch135.2.1

theorem checked137 : fastSearch 6 11 [2, 1, 5, 4, 0, 7, 6, 3] = out137 :=
  of_decide_eq_true checkedBatch135.2.2.1

theorem next138 : fastNext 6 [1, 2, 0, 4, 5, 3, 6, 7] = [[[1, 2], [0, 4], [5], [3], [6], [7]], [[1, 2], [0], [4, 5], [3], [6], [7]], [[1], [2], [0, 4, 5], [3], [6], [7]], [[1], [2], [0, 4, 5], [3, 6], [7]], [[1], [2], [0, 4, 5], [3], [6, 7]], [[1], [2], [0], [4], [5], [3, 6, 7]], [[1, 2], [0, 4], [5], [3, 6, 7]], [[1, 2], [0], [4, 5], [3, 6, 7]], [[1], [2], [0, 4, 5], [3, 6, 7]], [[1, 2], [0, 4, 5], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch135.2.2.2.1

theorem checked139 : fastSearch 6 10 [4, 1, 5, 0, 2, 3, 6, 7] = out139 :=
  of_decide_eq_true checkedBatch135.2.2.2.2

end MarkedDeterminantCoverage6
