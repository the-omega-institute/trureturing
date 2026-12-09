/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction15
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction15.checked300
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out300 : List Schedule := []

def out301 : List Schedule := []

def out302 : List Schedule := []

def out303 : List Schedule := []

private theorem checkedBatch300 :
    (decide (fastSearch 5 12 [2, 1, 3, 0, 5, 4, 7, 6] = out300) = true) ∧
    (decide (fastSearch 5 12 [2, 1, 0, 3, 5, 7, 6, 4] = out301) = true) ∧
    (decide (fastSearch 5 12 [2, 1, 0, 5, 3, 7, 6, 4] = out302) = true) ∧
    (decide (fastSearch 5 12 [2, 1, 5, 3, 0, 7, 6, 4] = out303) = true) ∧
    (decide (fastNext 5 [2, 1, 0, 3, 5, 4, 6, 7] = [[[2], [1], [0, 3], [5], [4, 6], [7]],
      [[2], [1], [0, 3], [5], [4], [6, 7]],
      [[2], [1], [0], [3], [5], [4, 6, 7]],
      [[2], [1], [0], [3, 5], [4, 6, 7]],
      [[2], [1], [0, 3, 5], [4, 6, 7]]]) = true) := by decide +kernel

theorem checked300 : fastSearch 5 12 [2, 1, 3, 0, 5, 4, 7, 6] = out300 :=
  of_decide_eq_true checkedBatch300.1

theorem checked301 : fastSearch 5 12 [2, 1, 0, 3, 5, 7, 6, 4] = out301 :=
  of_decide_eq_true checkedBatch300.2.1

theorem checked302 : fastSearch 5 12 [2, 1, 0, 5, 3, 7, 6, 4] = out302 :=
  of_decide_eq_true checkedBatch300.2.2.1

theorem checked303 : fastSearch 5 12 [2, 1, 5, 3, 0, 7, 6, 4] = out303 :=
  of_decide_eq_true checkedBatch300.2.2.2.1

theorem next304 : fastNext 5 [2, 1, 0, 3, 5, 4, 6, 7] = [[[2], [1], [0, 3], [5], [4, 6], [7]], [[2], [1], [0, 3], [5], [4], [6, 7]], [[2], [1], [0], [3], [5], [4, 6, 7]], [[2], [1], [0], [3, 5], [4, 6, 7]], [[2], [1], [0, 3, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch300.2.2.2.2

def out305 : List Schedule := [[[[3], [0], [2, 6], [5], [1], [4, 7]], [[3], [0, 6], [2], [5], [1, 7], [4]], [[3], [6], [0], [2, 5, 7], [1], [4]], [[3], [6], [0, 7], [5], [2], [1, 4]], [[3, 6, 7], [0, 5], [2], [4], [1]], [[7], [6], [3, 5], [0, 2, 4], [1]], [[7], [6], [5], [3, 4], [2], [0, 1]]]]

def out306 : List Schedule := []

def out307 : List Schedule := []

def out309 : List Schedule := []

private theorem checkedBatch305 :
    (decide (fastSearch 5 11 [3, 0, 2, 6, 5, 1, 4, 7] = out305) = true) ∧
    (decide (fastSearch 5 11 [3, 2, 0, 1, 5, 6, 7, 4] = out306) = true) ∧
    (decide (fastSearch 5 11 [3, 2, 0, 6, 5, 1, 7, 4] = out307) = true) ∧
    (decide (fastNext 5 [3, 0, 2, 1, 5, 6, 4, 7] = [[[3], [0], [2], [1, 5, 6], [4], [7]],
      [[3], [0, 2], [1], [5], [6], [4, 7]],
      [[3], [0, 2], [1, 5, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 5 12 [3, 0, 2, 1, 5, 4, 7, 6] = out309) = true) := by decide +kernel

theorem checked305 : fastSearch 5 11 [3, 0, 2, 6, 5, 1, 4, 7] = out305 :=
  of_decide_eq_true checkedBatch305.1

theorem checked306 : fastSearch 5 11 [3, 2, 0, 1, 5, 6, 7, 4] = out306 :=
  of_decide_eq_true checkedBatch305.2.1

theorem checked307 : fastSearch 5 11 [3, 2, 0, 6, 5, 1, 7, 4] = out307 :=
  of_decide_eq_true checkedBatch305.2.2.1

theorem next308 : fastNext 5 [3, 0, 2, 1, 5, 6, 4, 7] = [[[3], [0], [2], [1, 5, 6], [4], [7]], [[3], [0, 2], [1], [5], [6], [4, 7]], [[3], [0, 2], [1, 5, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch305.2.2.2.1

theorem checked309 : fastSearch 5 12 [3, 0, 2, 1, 5, 4, 7, 6] = out309 :=
  of_decide_eq_true checkedBatch305.2.2.2.2

def out310 : List Schedule := []

def out311 : List Schedule := [[[[0, 3], [2], [5], [1, 7], [6], [4]], [[3], [0], [2, 5, 7], [1], [6], [4]], [[3], [0, 7], [5], [2], [1, 6], [4]], [[3, 7], [0], [5], [2, 6], [1], [4]], [[7], [3], [0, 5, 6], [2], [1], [4]], [[7], [3, 6], [5], [0], [2], [1, 4]], [[7], [6], [3, 5], [0, 2, 4], [1]], [[7], [6], [5], [3, 4], [2], [0, 1]]], [[[0, 3], [2], [5], [1, 7], [6], [4]], [[3], [0, 2, 5, 7], [1, 6], [4]], [[3], [7], [5], [2], [0, 6], [1, 4]], [[3], [7], [5], [2, 6], [0, 4], [1]], [[3, 7], [5], [6], [2, 4], [0], [1]], [[7], [3, 5, 6], [4], [2], [0], [1]], [[7], [6], [5], [3, 4], [2], [0, 1]]]]

def out313 : List Schedule := []

def out314 : List Schedule := []

private theorem checkedBatch310 :
    (decide (fastSearch 5 12 [0, 3, 2, 1, 5, 7, 6, 4] = out310) = true) ∧
    (decide (fastSearch 5 12 [0, 3, 2, 5, 1, 7, 6, 4] = out311) = true) ∧
    (decide (fastNext 5 [0, 3, 2, 1, 5, 4, 6, 7] = [[[0, 3], [2], [1], [5], [4, 6], [7]],
      [[0, 3], [2], [1], [5], [4], [6, 7]],
      [[0], [3], [2], [1], [5], [4, 6, 7]],
      [[0], [3], [2], [1, 5], [4, 6, 7]]]) = true) ∧
    (decide (fastSearch 5 13 [3, 2, 1, 0, 5, 4, 6, 7] = out313) = true) ∧
    (decide (fastSearch 5 13 [2, 1, 0, 5, 4, 3, 6, 7] = out314) = true) := by decide +kernel

theorem checked310 : fastSearch 5 12 [0, 3, 2, 1, 5, 7, 6, 4] = out310 :=
  of_decide_eq_true checkedBatch310.1

theorem checked311 : fastSearch 5 12 [0, 3, 2, 5, 1, 7, 6, 4] = out311 :=
  of_decide_eq_true checkedBatch310.2.1

theorem next312 : fastNext 5 [0, 3, 2, 1, 5, 4, 6, 7] = [[[0, 3], [2], [1], [5], [4, 6], [7]], [[0, 3], [2], [1], [5], [4], [6, 7]], [[0], [3], [2], [1], [5], [4, 6, 7]], [[0], [3], [2], [1, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch310.2.2.1

theorem checked313 : fastSearch 5 13 [3, 2, 1, 0, 5, 4, 6, 7] = out313 :=
  of_decide_eq_true checkedBatch310.2.2.2.1

theorem checked314 : fastSearch 5 13 [2, 1, 0, 5, 4, 3, 6, 7] = out314 :=
  of_decide_eq_true checkedBatch310.2.2.2.2

def out315 : List Schedule := []

def out316 : List Schedule := []

def out317 : List Schedule := []

def out318 : List Schedule := []

def out319 : List Schedule := []

private theorem checkedBatch315 :
    (decide (fastSearch 5 13 [1, 0, 5, 4, 3, 2, 6, 7] = out315) = true) ∧
    (decide (fastSearch 5 13 [0, 5, 4, 3, 2, 1, 6, 7] = out316) = true) ∧
    (decide (fastSearch 5 13 [5, 4, 3, 2, 1, 0, 6, 7] = out317) = true) ∧
    (decide (fastSearch 5 12 [2, 1, 3, 0, 6, 4, 5, 7] = out318) = true) ∧
    (decide (fastSearch 5 12 [2, 1, 0, 6, 4, 3, 5, 7] = out319) = true) := by decide +kernel

theorem checked315 : fastSearch 5 13 [1, 0, 5, 4, 3, 2, 6, 7] = out315 :=
  of_decide_eq_true checkedBatch315.1

theorem checked316 : fastSearch 5 13 [0, 5, 4, 3, 2, 1, 6, 7] = out316 :=
  of_decide_eq_true checkedBatch315.2.1

theorem checked317 : fastSearch 5 13 [5, 4, 3, 2, 1, 0, 6, 7] = out317 :=
  of_decide_eq_true checkedBatch315.2.2.1

theorem checked318 : fastSearch 5 12 [2, 1, 3, 0, 6, 4, 5, 7] = out318 :=
  of_decide_eq_true checkedBatch315.2.2.2.1

theorem checked319 : fastSearch 5 12 [2, 1, 0, 6, 4, 3, 5, 7] = out319 :=
  of_decide_eq_true checkedBatch315.2.2.2.2

end MarkedDeterminantCoverage5
