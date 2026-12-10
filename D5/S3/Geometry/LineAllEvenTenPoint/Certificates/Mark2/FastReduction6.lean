/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction6
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction6.checked120
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out120 : List Schedule := []

def out122 : List Schedule := []

def out123 : List Schedule := []

def out124 : List Schedule := []

private theorem checkedBatch120 :
    (decide (fastSearch 2 11 [1, 5, 2, 0, 7, 4, 3, 6] = out120) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 5, 3, 4, 7, 6] = [[[1], [0, 2, 5], [3], [4], [7], [6]],
      [[1], [0], [2], [5], [3, 4, 7], [6]],
      [[1], [0, 2], [5], [3, 4, 7], [6]],
      [[1], [0], [2, 5], [3, 4, 7], [6]],
      [[1], [0, 2, 5], [3, 4, 7], [6]]]) = true) ∧
    (decide (fastSearch 2 12 [1, 5, 3, 2, 0, 4, 7, 6] = out122) = true) ∧
    (decide (fastSearch 2 12 [1, 0, 2, 3, 5, 7, 6, 4] = out123) = true) ∧
    (decide (fastSearch 2 12 [1, 2, 0, 3, 5, 7, 6, 4] = out124) = true) := by decide +kernel

theorem checked120 : fastSearch 2 11 [1, 5, 2, 0, 7, 4, 3, 6] = out120 :=
  of_decide_eq_true checkedBatch120.1

theorem next121 : fastNext 2 [1, 0, 2, 5, 3, 4, 7, 6] = [[[1], [0, 2, 5], [3], [4], [7], [6]], [[1], [0], [2], [5], [3, 4, 7], [6]], [[1], [0, 2], [5], [3, 4, 7], [6]], [[1], [0], [2, 5], [3, 4, 7], [6]], [[1], [0, 2, 5], [3, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch120.2.1

theorem checked122 : fastSearch 2 12 [1, 5, 3, 2, 0, 4, 7, 6] = out122 :=
  of_decide_eq_true checkedBatch120.2.2.1

theorem checked123 : fastSearch 2 12 [1, 0, 2, 3, 5, 7, 6, 4] = out123 :=
  of_decide_eq_true checkedBatch120.2.2.2.1

theorem checked124 : fastSearch 2 12 [1, 2, 0, 3, 5, 7, 6, 4] = out124 :=
  of_decide_eq_true checkedBatch120.2.2.2.2

def out125 : List Schedule := []

def out126 : List Schedule := []

def out127 : List Schedule := []

def out128 : List Schedule := []

private theorem checkedBatch125 :
    (decide (fastSearch 2 12 [1, 0, 3, 2, 5, 7, 6, 4] = out125) = true) ∧
    (decide (fastSearch 2 12 [1, 3, 2, 0, 5, 7, 6, 4] = out126) = true) ∧
    (decide (fastSearch 2 12 [1, 0, 5, 3, 2, 7, 6, 4] = out127) = true) ∧
    (decide (fastSearch 2 12 [1, 5, 3, 2, 0, 7, 6, 4] = out128) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 3, 5, 4, 6, 7] = [[[1], [0, 2, 3], [5], [4], [6], [7]],
      [[1], [0], [2], [3, 5], [4, 6], [7]],
      [[1], [0, 2, 3, 5], [4, 6], [7]],
      [[1], [0], [2], [3, 5], [4], [6, 7]],
      [[1], [0, 2, 3, 5], [4], [6, 7]],
      [[1], [0], [2], [3], [5], [4, 6, 7]],
      [[1], [0, 2], [3], [5], [4, 6, 7]],
      [[1], [0], [2, 3], [5], [4, 6, 7]],
      [[1], [0, 2, 3], [5], [4, 6, 7]],
      [[1], [0], [2, 3, 5], [4, 6, 7]],
      [[1], [0, 2, 3, 5], [4, 6, 7]]]) = true) := by decide +kernel

theorem checked125 : fastSearch 2 12 [1, 0, 3, 2, 5, 7, 6, 4] = out125 :=
  of_decide_eq_true checkedBatch125.1

theorem checked126 : fastSearch 2 12 [1, 3, 2, 0, 5, 7, 6, 4] = out126 :=
  of_decide_eq_true checkedBatch125.2.1

theorem checked127 : fastSearch 2 12 [1, 0, 5, 3, 2, 7, 6, 4] = out127 :=
  of_decide_eq_true checkedBatch125.2.2.1

theorem checked128 : fastSearch 2 12 [1, 5, 3, 2, 0, 7, 6, 4] = out128 :=
  of_decide_eq_true checkedBatch125.2.2.2.1

theorem next129 : fastNext 2 [1, 0, 2, 3, 5, 4, 6, 7] = [[[1], [0, 2, 3], [5], [4], [6], [7]], [[1], [0], [2], [3, 5], [4, 6], [7]], [[1], [0, 2, 3, 5], [4, 6], [7]], [[1], [0], [2], [3, 5], [4], [6, 7]], [[1], [0, 2, 3, 5], [4], [6, 7]], [[1], [0], [2], [3], [5], [4, 6, 7]], [[1], [0, 2], [3], [5], [4, 6, 7]], [[1], [0], [2, 3], [5], [4, 6, 7]], [[1], [0, 2, 3], [5], [4, 6, 7]], [[1], [0], [2, 3, 5], [4, 6, 7]], [[1], [0, 2, 3, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch125.2.2.2.2

def out130 : List Schedule := []

def out131 : List Schedule := []

def out132 : List Schedule := []

def out133 : List Schedule := []

def out134 : List Schedule := []

private theorem checkedBatch130 :
    (decide (fastSearch 2 13 [3, 2, 1, 0, 5, 4, 6, 7] = out130) = true) ∧
    (decide (fastSearch 2 11 [5, 0, 2, 4, 1, 3, 6, 7] = out131) = true) ∧
    (decide (fastSearch 2 11 [5, 0, 2, 1, 4, 6, 3, 7] = out132) = true) ∧
    (decide (fastSearch 2 11 [0, 5, 2, 4, 1, 6, 3, 7] = out133) = true) ∧
    (decide (fastSearch 2 11 [5, 0, 2, 1, 4, 3, 7, 6] = out134) = true) := by decide +kernel

theorem checked130 : fastSearch 2 13 [3, 2, 1, 0, 5, 4, 6, 7] = out130 :=
  of_decide_eq_true checkedBatch130.1

theorem checked131 : fastSearch 2 11 [5, 0, 2, 4, 1, 3, 6, 7] = out131 :=
  of_decide_eq_true checkedBatch130.2.1

theorem checked132 : fastSearch 2 11 [5, 0, 2, 1, 4, 6, 3, 7] = out132 :=
  of_decide_eq_true checkedBatch130.2.2.1

theorem checked133 : fastSearch 2 11 [0, 5, 2, 4, 1, 6, 3, 7] = out133 :=
  of_decide_eq_true checkedBatch130.2.2.2.1

theorem checked134 : fastSearch 2 11 [5, 0, 2, 1, 4, 3, 7, 6] = out134 :=
  of_decide_eq_true checkedBatch130.2.2.2.2

def out135 : List Schedule := []

def out136 : List Schedule := []

def out137 : List Schedule := []

def out139 : List Schedule := []

private theorem checkedBatch135 :
    (decide (fastSearch 2 11 [0, 5, 2, 4, 1, 3, 7, 6] = out135) = true) ∧
    (decide (fastSearch 2 11 [0, 5, 2, 1, 4, 7, 6, 3] = out136) = true) ∧
    (decide (fastSearch 2 11 [5, 0, 2, 4, 1, 7, 6, 3] = out137) = true) ∧
    (decide (fastNext 2 [0, 5, 2, 1, 4, 3, 6, 7] = [[[0, 5], [2], [1, 4], [3], [6], [7]],
      [[0, 5], [2], [1], [4], [3, 6], [7]],
      [[0], [5], [2], [1, 4], [3, 6], [7]],
      [[0, 5], [2], [1], [4], [3], [6, 7]],
      [[0], [5], [2], [1, 4], [3], [6, 7]],
      [[0], [5], [2], [1], [4], [3, 6, 7]],
      [[0, 5], [2], [1, 4], [3, 6, 7]]]) = true) ∧
    (decide (fastSearch 2 11 [1, 5, 2, 0, 4, 6, 3, 7] = out139) = true) := by decide +kernel

theorem checked135 : fastSearch 2 11 [0, 5, 2, 4, 1, 3, 7, 6] = out135 :=
  of_decide_eq_true checkedBatch135.1

theorem checked136 : fastSearch 2 11 [0, 5, 2, 1, 4, 7, 6, 3] = out136 :=
  of_decide_eq_true checkedBatch135.2.1

theorem checked137 : fastSearch 2 11 [5, 0, 2, 4, 1, 7, 6, 3] = out137 :=
  of_decide_eq_true checkedBatch135.2.2.1

theorem next138 : fastNext 2 [0, 5, 2, 1, 4, 3, 6, 7] = [[[0, 5], [2], [1, 4], [3], [6], [7]], [[0, 5], [2], [1], [4], [3, 6], [7]], [[0], [5], [2], [1, 4], [3, 6], [7]], [[0, 5], [2], [1], [4], [3], [6, 7]], [[0], [5], [2], [1, 4], [3], [6, 7]], [[0], [5], [2], [1], [4], [3, 6, 7]], [[0, 5], [2], [1, 4], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch135.2.2.2.1

theorem checked139 : fastSearch 2 11 [1, 5, 2, 0, 4, 6, 3, 7] = out139 :=
  of_decide_eq_true checkedBatch135.2.2.2.2

end MarkedDeterminantCoverage2
