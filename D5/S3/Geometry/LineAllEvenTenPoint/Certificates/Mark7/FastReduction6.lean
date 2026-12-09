/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction6
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction6.checked120
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out120 : List Schedule := []

def out121 : List Schedule := []

def out122 : List Schedule := []

def out123 : List Schedule := []

private theorem checkedBatch120 :
    (decide (fastSearch 7 10 [3, 1, 5, 0, 4, 2, 6, 7] = out120) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 5, 0, 2, 6, 4, 7] = out121) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 0, 5, 6, 4, 2, 7] = out122) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 5, 0, 7, 6, 4, 2] = out123) = true) ∧
    (decide (fastNext 7 [3, 1, 0, 5, 2, 4, 6, 7] = [[[3], [1], [0, 5], [2, 4], [6], [7]],
      [[3], [1], [0, 5], [2], [4, 6], [7]],
      [[3], [1], [0], [5], [2, 4, 6], [7]],
      [[3], [1], [0, 5], [2, 4, 6, 7]]]) = true) := by decide +kernel

theorem checked120 : fastSearch 7 10 [3, 1, 5, 0, 4, 2, 6, 7] = out120 :=
  of_decide_eq_true checkedBatch120.1

theorem checked121 : fastSearch 7 10 [3, 1, 5, 0, 2, 6, 4, 7] = out121 :=
  of_decide_eq_true checkedBatch120.2.1

theorem checked122 : fastSearch 7 10 [3, 1, 0, 5, 6, 4, 2, 7] = out122 :=
  of_decide_eq_true checkedBatch120.2.2.1

theorem checked123 : fastSearch 7 10 [3, 1, 5, 0, 7, 6, 4, 2] = out123 :=
  of_decide_eq_true checkedBatch120.2.2.2.1

theorem next124 : fastNext 7 [3, 1, 0, 5, 2, 4, 6, 7] = [[[3], [1], [0, 5], [2, 4], [6], [7]], [[3], [1], [0, 5], [2], [4, 6], [7]], [[3], [1], [0], [5], [2, 4, 6], [7]], [[3], [1], [0, 5], [2, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch120.2.2.2.2

def out125 : List Schedule := []

def out126 : List Schedule := []

def out127 : List Schedule := []

def out128 : List Schedule := []

def out129 : List Schedule := []

private theorem checkedBatch125 :
    (decide (fastSearch 7 10 [5, 3, 1, 2, 0, 4, 6, 7] = out125) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 5, 2, 4, 0, 6, 7] = out126) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 3, 2, 4, 0, 6, 7] = out127) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 5, 2, 0, 6, 4, 7] = out128) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 3, 2, 0, 6, 4, 7] = out129) = true) := by decide +kernel

theorem checked125 : fastSearch 7 10 [5, 3, 1, 2, 0, 4, 6, 7] = out125 :=
  of_decide_eq_true checkedBatch125.1

theorem checked126 : fastSearch 7 10 [3, 1, 5, 2, 4, 0, 6, 7] = out126 :=
  of_decide_eq_true checkedBatch125.2.1

theorem checked127 : fastSearch 7 10 [1, 5, 3, 2, 4, 0, 6, 7] = out127 :=
  of_decide_eq_true checkedBatch125.2.2.1

theorem checked128 : fastSearch 7 10 [3, 1, 5, 2, 0, 6, 4, 7] = out128 :=
  of_decide_eq_true checkedBatch125.2.2.2.1

theorem checked129 : fastSearch 7 10 [1, 5, 3, 2, 0, 6, 4, 7] = out129 :=
  of_decide_eq_true checkedBatch125.2.2.2.2

def out130 : List Schedule := []

def out131 : List Schedule := []

def out132 : List Schedule := []

def out133 : List Schedule := []

def out134 : List Schedule := []

private theorem checkedBatch130 :
    (decide (fastSearch 7 10 [1, 3, 5, 2, 6, 4, 0, 7] = out130) = true) ∧
    (decide (fastSearch 7 10 [5, 3, 1, 2, 6, 4, 0, 7] = out131) = true) ∧
    (decide (fastSearch 7 10 [5, 3, 1, 2, 0, 4, 7, 6] = out132) = true) ∧
    (decide (fastSearch 7 10 [5, 3, 1, 2, 0, 7, 6, 4] = out133) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 5, 2, 7, 6, 4, 0] = out134) = true) := by decide +kernel

theorem checked130 : fastSearch 7 10 [1, 3, 5, 2, 6, 4, 0, 7] = out130 :=
  of_decide_eq_true checkedBatch130.1

theorem checked131 : fastSearch 7 10 [5, 3, 1, 2, 6, 4, 0, 7] = out131 :=
  of_decide_eq_true checkedBatch130.2.1

theorem checked132 : fastSearch 7 10 [5, 3, 1, 2, 0, 4, 7, 6] = out132 :=
  of_decide_eq_true checkedBatch130.2.2.1

theorem checked133 : fastSearch 7 10 [5, 3, 1, 2, 0, 7, 6, 4] = out133 :=
  of_decide_eq_true checkedBatch130.2.2.2.1

theorem checked134 : fastSearch 7 10 [3, 1, 5, 2, 7, 6, 4, 0] = out134 :=
  of_decide_eq_true checkedBatch130.2.2.2.2

def out135 : List Schedule := []

def out136 : List Schedule := []

def out138 : List Schedule := []

def out139 : List Schedule := []

private theorem checkedBatch135 :
    (decide (fastSearch 7 10 [1, 5, 3, 2, 7, 6, 4, 0] = out135) = true) ∧
    (decide (fastSearch 7 10 [5, 3, 1, 2, 7, 6, 4, 0] = out136) = true) ∧
    (decide (fastNext 7 [1, 3, 5, 2, 0, 4, 6, 7] = [[[1, 3, 5], [2], [0], [4], [6], [7]],
      [[1, 3], [5], [2], [0, 4], [6], [7]],
      [[1], [3, 5], [2], [0, 4], [6], [7]],
      [[1, 3], [5], [2], [0], [4, 6], [7]],
      [[1], [3, 5], [2], [0], [4, 6], [7]],
      [[1], [3], [5], [2], [0, 4, 6], [7]],
      [[1, 3, 5], [2], [0, 4, 6], [7]],
      [[1, 3, 5], [2], [0], [4], [6, 7]],
      [[1, 3, 5], [2], [0], [4, 6, 7]],
      [[1, 3], [5], [2], [0, 4, 6, 7]],
      [[1], [3, 5], [2], [0, 4, 6, 7]],
      [[1, 3, 5], [2], [0, 4, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 0, 2, 5, 6, 4, 7] = out138) = true) ∧
    (decide (fastSearch 7 11 [1, 3, 2, 0, 5, 6, 4, 7] = out139) = true) := by decide +kernel

theorem checked135 : fastSearch 7 10 [1, 5, 3, 2, 7, 6, 4, 0] = out135 :=
  of_decide_eq_true checkedBatch135.1

theorem checked136 : fastSearch 7 10 [5, 3, 1, 2, 7, 6, 4, 0] = out136 :=
  of_decide_eq_true checkedBatch135.2.1

theorem next137 : fastNext 7 [1, 3, 5, 2, 0, 4, 6, 7] = [[[1, 3, 5], [2], [0], [4], [6], [7]], [[1, 3], [5], [2], [0, 4], [6], [7]], [[1], [3, 5], [2], [0, 4], [6], [7]], [[1, 3], [5], [2], [0], [4, 6], [7]], [[1], [3, 5], [2], [0], [4, 6], [7]], [[1], [3], [5], [2], [0, 4, 6], [7]], [[1, 3, 5], [2], [0, 4, 6], [7]], [[1, 3, 5], [2], [0], [4], [6, 7]], [[1, 3, 5], [2], [0], [4, 6, 7]], [[1, 3], [5], [2], [0, 4, 6, 7]], [[1], [3, 5], [2], [0, 4, 6, 7]], [[1, 3, 5], [2], [0, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch135.2.2.1

theorem checked138 : fastSearch 7 11 [3, 1, 0, 2, 5, 6, 4, 7] = out138 :=
  of_decide_eq_true checkedBatch135.2.2.2.1

theorem checked139 : fastSearch 7 11 [1, 3, 2, 0, 5, 6, 4, 7] = out139 :=
  of_decide_eq_true checkedBatch135.2.2.2.2

end MarkedDeterminantCoverage7
