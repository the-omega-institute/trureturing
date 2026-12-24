/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction6
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction6.checked120
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out120 : List Schedule := []

def out121 : List Schedule := []

def out122 : List Schedule := []

def out123 : List Schedule := []

def out124 : List Schedule := []

private theorem checkedBatch120 :
    (decide (fastSearch 0 10 [0, 4, 2, 6, 3, 5, 1, 7] = out120) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 6, 4, 3, 5, 1, 7] = out121) = true) ∧
    (decide (fastSearch 0 10 [6, 4, 2, 0, 3, 5, 1, 7] = out122) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 2, 6, 3, 1, 7, 5] = out123) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 6, 4, 3, 1, 7, 5] = out124) = true) := by decide +kernel

theorem checked120 : fastSearch 0 10 [0, 4, 2, 6, 3, 5, 1, 7] = out120 :=
  of_decide_eq_true checkedBatch120.1

theorem checked121 : fastSearch 0 10 [0, 2, 6, 4, 3, 5, 1, 7] = out121 :=
  of_decide_eq_true checkedBatch120.2.1

theorem checked122 : fastSearch 0 10 [6, 4, 2, 0, 3, 5, 1, 7] = out122 :=
  of_decide_eq_true checkedBatch120.2.2.1

theorem checked123 : fastSearch 0 10 [0, 4, 2, 6, 3, 1, 7, 5] = out123 :=
  of_decide_eq_true checkedBatch120.2.2.2.1

theorem checked124 : fastSearch 0 10 [0, 2, 6, 4, 3, 1, 7, 5] = out124 :=
  of_decide_eq_true checkedBatch120.2.2.2.2

def out125 : List Schedule := []

def out126 : List Schedule := []

def out127 : List Schedule := []

def out128 : List Schedule := []

def out129 : List Schedule := []

private theorem checkedBatch125 :
    (decide (fastSearch 0 10 [6, 4, 2, 0, 3, 1, 7, 5] = out125) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 4, 6, 3, 7, 5, 1] = out126) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 4, 6, 3, 7, 5, 1] = out127) = true) ∧
    (decide (fastSearch 0 10 [4, 2, 0, 6, 3, 7, 5, 1] = out128) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 4, 2, 3, 7, 5, 1] = out129) = true) := by decide +kernel

theorem checked125 : fastSearch 0 10 [6, 4, 2, 0, 3, 1, 7, 5] = out125 :=
  of_decide_eq_true checkedBatch125.1

theorem checked126 : fastSearch 0 10 [0, 2, 4, 6, 3, 7, 5, 1] = out126 :=
  of_decide_eq_true checkedBatch125.2.1

theorem checked127 : fastSearch 0 10 [2, 0, 4, 6, 3, 7, 5, 1] = out127 :=
  of_decide_eq_true checkedBatch125.2.2.1

theorem checked128 : fastSearch 0 10 [4, 2, 0, 6, 3, 7, 5, 1] = out128 :=
  of_decide_eq_true checkedBatch125.2.2.2.1

theorem checked129 : fastSearch 0 10 [0, 6, 4, 2, 3, 7, 5, 1] = out129 :=
  of_decide_eq_true checkedBatch125.2.2.2.2

def out130 : List Schedule := []

def out132 : List Schedule := []

def out133 : List Schedule := []

def out134 : List Schedule := []

private theorem checkedBatch130 :
    (decide (fastSearch 0 10 [6, 4, 2, 0, 3, 7, 5, 1] = out130) = true) ∧
    (decide (fastNext 0 [0, 2, 4, 6, 3, 1, 5, 7] = [[[0], [2, 4, 6], [3], [1], [5], [7]],
      [[0], [2, 4], [6], [3], [1, 5], [7]],
      [[0], [2], [4, 6], [3], [1, 5], [7]],
      [[0, 2, 4, 6], [3], [1, 5], [7]],
      [[0], [2, 4], [6], [3], [1], [5, 7]],
      [[0], [2], [4, 6], [3], [1], [5, 7]],
      [[0, 2, 4, 6], [3], [1], [5, 7]],
      [[0], [2], [4], [6], [3], [1, 5, 7]],
      [[0, 2], [4], [6], [3], [1, 5, 7]],
      [[0, 2, 4], [6], [3], [1, 5, 7]],
      [[0], [2, 4, 6], [3], [1, 5, 7]],
      [[0, 2, 4, 6], [3], [1, 5, 7]]]) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 4, 6, 3, 1, 5, 7] = out132) = true) ∧
    (decide (fastSearch 0 11 [4, 2, 0, 6, 3, 1, 5, 7] = out133) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 2, 1, 3, 6, 7, 5] = out134) = true) := by decide +kernel

theorem checked130 : fastSearch 0 10 [6, 4, 2, 0, 3, 7, 5, 1] = out130 :=
  of_decide_eq_true checkedBatch130.1

theorem next131 : fastNext 0 [0, 2, 4, 6, 3, 1, 5, 7] = [[[0], [2, 4, 6], [3], [1], [5], [7]], [[0], [2, 4], [6], [3], [1, 5], [7]], [[0], [2], [4, 6], [3], [1, 5], [7]], [[0, 2, 4, 6], [3], [1, 5], [7]], [[0], [2, 4], [6], [3], [1], [5, 7]], [[0], [2], [4, 6], [3], [1], [5, 7]], [[0, 2, 4, 6], [3], [1], [5, 7]], [[0], [2], [4], [6], [3], [1, 5, 7]], [[0, 2], [4], [6], [3], [1, 5, 7]], [[0, 2, 4], [6], [3], [1, 5, 7]], [[0], [2, 4, 6], [3], [1, 5, 7]], [[0, 2, 4, 6], [3], [1, 5, 7]]] :=
  of_decide_eq_true checkedBatch130.2.1

theorem checked132 : fastSearch 0 11 [2, 0, 4, 6, 3, 1, 5, 7] = out132 :=
  of_decide_eq_true checkedBatch130.2.2.1

theorem checked133 : fastSearch 0 11 [4, 2, 0, 6, 3, 1, 5, 7] = out133 :=
  of_decide_eq_true checkedBatch130.2.2.2.1

theorem checked134 : fastSearch 0 11 [0, 4, 2, 1, 3, 6, 7, 5] = out134 :=
  of_decide_eq_true checkedBatch130.2.2.2.2

def out135 : List Schedule := []

def out136 : List Schedule := []

def out137 : List Schedule := []

def out138 : List Schedule := []

def out139 : List Schedule := []

private theorem checkedBatch135 :
    (decide (fastSearch 0 11 [0, 2, 4, 3, 1, 6, 7, 5] = out135) = true) ∧
    (decide (fastSearch 0 11 [4, 2, 0, 3, 1, 6, 7, 5] = out136) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 2, 1, 6, 7, 3, 5] = out137) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 4, 2, 1, 7, 3, 5] = out138) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 2, 6, 7, 1, 3, 5] = out139) = true) := by decide +kernel

theorem checked135 : fastSearch 0 11 [0, 2, 4, 3, 1, 6, 7, 5] = out135 :=
  of_decide_eq_true checkedBatch135.1

theorem checked136 : fastSearch 0 11 [4, 2, 0, 3, 1, 6, 7, 5] = out136 :=
  of_decide_eq_true checkedBatch135.2.1

theorem checked137 : fastSearch 0 10 [0, 4, 2, 1, 6, 7, 3, 5] = out137 :=
  of_decide_eq_true checkedBatch135.2.2.1

theorem checked138 : fastSearch 0 9 [0, 6, 4, 2, 1, 7, 3, 5] = out138 :=
  of_decide_eq_true checkedBatch135.2.2.2.1

theorem checked139 : fastSearch 0 9 [0, 4, 2, 6, 7, 1, 3, 5] = out139 :=
  of_decide_eq_true checkedBatch135.2.2.2.2

end MarkedDeterminantCoverage0
