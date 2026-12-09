/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction6
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction6.checked120
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out120 : List Schedule := []

def out121 : List Schedule := []

def out122 : List Schedule := []

def out124 : List Schedule := []

private theorem checkedBatch120 :
    (decide (fastSearch 5 10 [0, 3, 4, 2, 7, 5, 6, 1] = out120) = true) ∧
    (decide (fastSearch 5 10 [0, 3, 2, 7, 4, 5, 6, 1] = out121) = true) ∧
    (decide (fastSearch 5 10 [3, 0, 7, 4, 2, 5, 6, 1] = out122) = true) ∧
    (decide (fastNext 5 [0, 3, 2, 4, 7, 5, 1, 6] = [[[0, 3], [2, 4], [7], [5], [1], [6]],
      [[0, 3], [2], [4, 7], [5], [1], [6]],
      [[0], [3], [2, 4, 7], [5], [1], [6]],
      [[0, 3], [2], [4], [7], [5], [1, 6]],
      [[0], [3], [2, 4], [7], [5], [1, 6]],
      [[0], [3], [2], [4, 7], [5], [1, 6]],
      [[0, 3], [2, 4, 7], [5], [1, 6]]]) = true) ∧
    (decide (fastSearch 5 11 [3, 0, 4, 2, 7, 5, 1, 6] = out124) = true) := by decide +kernel

theorem checked120 : fastSearch 5 10 [0, 3, 4, 2, 7, 5, 6, 1] = out120 :=
  of_decide_eq_true checkedBatch120.1

theorem checked121 : fastSearch 5 10 [0, 3, 2, 7, 4, 5, 6, 1] = out121 :=
  of_decide_eq_true checkedBatch120.2.1

theorem checked122 : fastSearch 5 10 [3, 0, 7, 4, 2, 5, 6, 1] = out122 :=
  of_decide_eq_true checkedBatch120.2.2.1

theorem next123 : fastNext 5 [0, 3, 2, 4, 7, 5, 1, 6] = [[[0, 3], [2, 4], [7], [5], [1], [6]], [[0, 3], [2], [4, 7], [5], [1], [6]], [[0], [3], [2, 4, 7], [5], [1], [6]], [[0, 3], [2], [4], [7], [5], [1, 6]], [[0], [3], [2, 4], [7], [5], [1, 6]], [[0], [3], [2], [4, 7], [5], [1, 6]], [[0, 3], [2, 4, 7], [5], [1, 6]]] :=
  of_decide_eq_true checkedBatch120.2.2.2.1

theorem checked124 : fastSearch 5 11 [3, 0, 4, 2, 7, 5, 1, 6] = out124 :=
  of_decide_eq_true checkedBatch120.2.2.2.2

def out126 : List Schedule := []

def out127 : List Schedule := []

def out128 : List Schedule := []

private theorem checkedBatch125 :
    (decide (fastNext 5 [0, 3, 2, 4, 1, 5, 7, 6] = [[[0, 3], [2, 4], [1], [5], [7], [6]],
      [[0], [3], [2], [4], [1, 5, 7], [6]],
      [[0, 3], [2, 4], [1, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 5 12 [3, 0, 2, 5, 4, 1, 7, 6] = out126) = true) ∧
    (decide (fastSearch 5 11 [3, 2, 0, 4, 7, 1, 6, 5] = out127) = true) ∧
    (decide (fastSearch 5 11 [3, 0, 4, 2, 7, 1, 6, 5] = out128) = true) ∧
    (decide (fastNext 5 [3, 0, 2, 4, 1, 7, 6, 5] = [[[3], [0, 2, 4], [1], [7], [6], [5]],
      [[3], [0, 2], [4], [1, 7], [6], [5]],
      [[3], [0], [2, 4], [1, 7], [6], [5]]]) = true) := by decide +kernel

theorem next125 : fastNext 5 [0, 3, 2, 4, 1, 5, 7, 6] = [[[0, 3], [2, 4], [1], [5], [7], [6]], [[0], [3], [2], [4], [1, 5, 7], [6]], [[0, 3], [2, 4], [1, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch125.1

theorem checked126 : fastSearch 5 12 [3, 0, 2, 5, 4, 1, 7, 6] = out126 :=
  of_decide_eq_true checkedBatch125.2.1

theorem checked127 : fastSearch 5 11 [3, 2, 0, 4, 7, 1, 6, 5] = out127 :=
  of_decide_eq_true checkedBatch125.2.2.1

theorem checked128 : fastSearch 5 11 [3, 0, 4, 2, 7, 1, 6, 5] = out128 :=
  of_decide_eq_true checkedBatch125.2.2.2.1

theorem next129 : fastNext 5 [3, 0, 2, 4, 1, 7, 6, 5] = [[[3], [0, 2, 4], [1], [7], [6], [5]], [[3], [0, 2], [4], [1, 7], [6], [5]], [[3], [0], [2, 4], [1, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch125.2.2.2.2

def out130 : List Schedule := []

def out131 : List Schedule := []

def out132 : List Schedule := []

def out134 : List Schedule := []

private theorem checkedBatch130 :
    (decide (fastSearch 5 12 [3, 0, 2, 1, 7, 6, 5, 4] = out130) = true) ∧
    (decide (fastSearch 5 12 [0, 3, 2, 7, 6, 5, 4, 1] = out131) = true) ∧
    (decide (fastSearch 5 12 [3, 0, 2, 7, 6, 5, 4, 1] = out132) = true) ∧
    (decide (fastNext 5 [0, 3, 2, 1, 4, 5, 6, 7] = [[[0, 3], [2], [1, 4], [5], [6], [7]],
      [[0], [3], [2], [1], [4, 5, 6], [7]],
      [[0, 3], [2], [1, 4, 5, 6], [7]],
      [[0, 3], [2], [1], [4], [5], [6, 7]],
      [[0], [3], [2], [1, 4], [5], [6, 7]],
      [[0, 3], [2], [1, 4, 5], [6, 7]],
      [[0, 3], [2], [1, 4], [5, 6, 7]],
      [[0, 3], [2], [1], [4, 5, 6, 7]],
      [[0], [3], [2], [1, 4, 5, 6, 7]],
      [[0, 3], [2], [1, 4, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 5 11 [4, 1, 2, 3, 0, 5, 6, 7] = out134) = true) := by decide +kernel

theorem checked130 : fastSearch 5 12 [3, 0, 2, 1, 7, 6, 5, 4] = out130 :=
  of_decide_eq_true checkedBatch130.1

theorem checked131 : fastSearch 5 12 [0, 3, 2, 7, 6, 5, 4, 1] = out131 :=
  of_decide_eq_true checkedBatch130.2.1

theorem checked132 : fastSearch 5 12 [3, 0, 2, 7, 6, 5, 4, 1] = out132 :=
  of_decide_eq_true checkedBatch130.2.2.1

theorem next133 : fastNext 5 [0, 3, 2, 1, 4, 5, 6, 7] = [[[0, 3], [2], [1, 4], [5], [6], [7]], [[0], [3], [2], [1], [4, 5, 6], [7]], [[0, 3], [2], [1, 4, 5, 6], [7]], [[0, 3], [2], [1], [4], [5], [6, 7]], [[0], [3], [2], [1, 4], [5], [6, 7]], [[0, 3], [2], [1, 4, 5], [6, 7]], [[0, 3], [2], [1, 4], [5, 6, 7]], [[0, 3], [2], [1], [4, 5, 6, 7]], [[0], [3], [2], [1, 4, 5, 6, 7]], [[0, 3], [2], [1, 4, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch130.2.2.2.1

theorem checked134 : fastSearch 5 11 [4, 1, 2, 3, 0, 5, 6, 7] = out134 :=
  of_decide_eq_true checkedBatch130.2.2.2.2

def out135 : List Schedule := []

def out136 : List Schedule := []

def out137 : List Schedule := []

def out138 : List Schedule := []

def out139 : List Schedule := []

private theorem checkedBatch135 :
    (decide (fastSearch 5 11 [1, 4, 2, 0, 6, 5, 3, 7] = out135) = true) ∧
    (decide (fastSearch 5 11 [4, 1, 2, 6, 5, 3, 0, 7] = out136) = true) ∧
    (decide (fastSearch 5 11 [4, 1, 2, 0, 3, 5, 7, 6] = out137) = true) ∧
    (decide (fastSearch 5 11 [1, 4, 2, 3, 0, 5, 7, 6] = out138) = true) ∧
    (decide (fastSearch 5 11 [4, 1, 2, 5, 3, 0, 7, 6] = out139) = true) := by decide +kernel

theorem checked135 : fastSearch 5 11 [1, 4, 2, 0, 6, 5, 3, 7] = out135 :=
  of_decide_eq_true checkedBatch135.1

theorem checked136 : fastSearch 5 11 [4, 1, 2, 6, 5, 3, 0, 7] = out136 :=
  of_decide_eq_true checkedBatch135.2.1

theorem checked137 : fastSearch 5 11 [4, 1, 2, 0, 3, 5, 7, 6] = out137 :=
  of_decide_eq_true checkedBatch135.2.2.1

theorem checked138 : fastSearch 5 11 [1, 4, 2, 3, 0, 5, 7, 6] = out138 :=
  of_decide_eq_true checkedBatch135.2.2.2.1

theorem checked139 : fastSearch 5 11 [4, 1, 2, 5, 3, 0, 7, 6] = out139 :=
  of_decide_eq_true checkedBatch135.2.2.2.2

end MarkedDeterminantCoverage5
