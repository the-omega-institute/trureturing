/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction15
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction15.checked300
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out300 : List Schedule := []

def out301 : List Schedule := []

def out302 : List Schedule := []

def out303 : List Schedule := []

def out304 : List Schedule := []

private theorem checkedBatch300 :
    (decide (fastSearch 1 11 [4, 1, 0, 6, 3, 2, 7, 5] = out300) = true) ∧
    (decide (fastSearch 1 11 [4, 1, 0, 3, 2, 7, 6, 5] = out301) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 4, 2, 7, 6, 3, 5] = out302) = true) ∧
    (decide (fastSearch 1 11 [1, 0, 4, 2, 7, 6, 3, 5] = out303) = true) ∧
    (decide (fastSearch 1 11 [0, 4, 1, 2, 7, 6, 3, 5] = out304) = true) := by decide +kernel

theorem checked300 : fastSearch 1 11 [4, 1, 0, 6, 3, 2, 7, 5] = out300 :=
  of_decide_eq_true checkedBatch300.1

theorem checked301 : fastSearch 1 11 [4, 1, 0, 3, 2, 7, 6, 5] = out301 :=
  of_decide_eq_true checkedBatch300.2.1

theorem checked302 : fastSearch 1 11 [0, 1, 4, 2, 7, 6, 3, 5] = out302 :=
  of_decide_eq_true checkedBatch300.2.2.1

theorem checked303 : fastSearch 1 11 [1, 0, 4, 2, 7, 6, 3, 5] = out303 :=
  of_decide_eq_true checkedBatch300.2.2.2.1

theorem checked304 : fastSearch 1 11 [0, 4, 1, 2, 7, 6, 3, 5] = out304 :=
  of_decide_eq_true checkedBatch300.2.2.2.2

def out305 : List Schedule := []

def out306 : List Schedule := []

def out307 : List Schedule := []

def out308 : List Schedule := []

private theorem checkedBatch305 :
    (decide (fastSearch 1 11 [4, 1, 0, 2, 7, 6, 3, 5] = out305) = true) ∧
    (decide (fastSearch 1 11 [1, 0, 4, 7, 6, 3, 2, 5] = out306) = true) ∧
    (decide (fastSearch 1 11 [0, 4, 1, 7, 6, 3, 2, 5] = out307) = true) ∧
    (decide (fastSearch 1 11 [4, 1, 0, 7, 6, 3, 2, 5] = out308) = true) ∧
    (decide (fastNext 1 [0, 1, 4, 2, 3, 6, 7, 5] = [[[0, 1, 4], [2], [3], [6], [7], [5]],
      [[0], [1], [4], [2, 3, 6], [7], [5]],
      [[0, 1], [4], [2, 3, 6], [7], [5]],
      [[0], [1, 4], [2, 3, 6], [7], [5]],
      [[0, 1, 4], [2, 3, 6], [7], [5]],
      [[0], [1], [4], [2, 3], [6, 7], [5]],
      [[0, 1, 4], [2, 3], [6, 7], [5]],
      [[0], [1], [4], [2], [3, 6, 7], [5]],
      [[0, 1], [4], [2], [3, 6, 7], [5]],
      [[0], [1, 4], [2], [3, 6, 7], [5]],
      [[0, 1, 4], [2], [3, 6, 7], [5]],
      [[0, 1], [4], [2, 3, 6, 7], [5]],
      [[0], [1, 4], [2, 3, 6, 7], [5]],
      [[0, 1, 4], [2, 3, 6, 7], [5]]]) = true) := by decide +kernel

theorem checked305 : fastSearch 1 11 [4, 1, 0, 2, 7, 6, 3, 5] = out305 :=
  of_decide_eq_true checkedBatch305.1

theorem checked306 : fastSearch 1 11 [1, 0, 4, 7, 6, 3, 2, 5] = out306 :=
  of_decide_eq_true checkedBatch305.2.1

theorem checked307 : fastSearch 1 11 [0, 4, 1, 7, 6, 3, 2, 5] = out307 :=
  of_decide_eq_true checkedBatch305.2.2.1

theorem checked308 : fastSearch 1 11 [4, 1, 0, 7, 6, 3, 2, 5] = out308 :=
  of_decide_eq_true checkedBatch305.2.2.2.1

theorem next309 : fastNext 1 [0, 1, 4, 2, 3, 6, 7, 5] = [[[0, 1, 4], [2], [3], [6], [7], [5]], [[0], [1], [4], [2, 3, 6], [7], [5]], [[0, 1], [4], [2, 3, 6], [7], [5]], [[0], [1, 4], [2, 3, 6], [7], [5]], [[0, 1, 4], [2, 3, 6], [7], [5]], [[0], [1], [4], [2, 3], [6, 7], [5]], [[0, 1, 4], [2, 3], [6, 7], [5]], [[0], [1], [4], [2], [3, 6, 7], [5]], [[0, 1], [4], [2], [3, 6, 7], [5]], [[0], [1, 4], [2], [3, 6, 7], [5]], [[0, 1, 4], [2], [3, 6, 7], [5]], [[0, 1], [4], [2, 3, 6, 7], [5]], [[0], [1, 4], [2, 3, 6, 7], [5]], [[0, 1, 4], [2, 3, 6, 7], [5]]] :=
  of_decide_eq_true checkedBatch305.2.2.2.2

def out310 : List Schedule := []

def out311 : List Schedule := []

def out312 : List Schedule := []

def out313 : List Schedule := []

def out314 : List Schedule := []

private theorem checkedBatch310 :
    (decide (fastSearch 1 12 [4, 2, 1, 0, 3, 6, 7, 5] = out310) = true) ∧
    (decide (fastSearch 1 11 [2, 1, 0, 4, 6, 3, 7, 5] = out311) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 6, 4, 2, 3, 7, 5] = out312) = true) ∧
    (decide (fastSearch 1 11 [1, 0, 6, 4, 2, 3, 7, 5] = out313) = true) ∧
    (decide (fastSearch 1 11 [6, 4, 2, 1, 0, 3, 7, 5] = out314) = true) := by decide +kernel

theorem checked310 : fastSearch 1 12 [4, 2, 1, 0, 3, 6, 7, 5] = out310 :=
  of_decide_eq_true checkedBatch310.1

theorem checked311 : fastSearch 1 11 [2, 1, 0, 4, 6, 3, 7, 5] = out311 :=
  of_decide_eq_true checkedBatch310.2.1

theorem checked312 : fastSearch 1 11 [0, 1, 6, 4, 2, 3, 7, 5] = out312 :=
  of_decide_eq_true checkedBatch310.2.2.1

theorem checked313 : fastSearch 1 11 [1, 0, 6, 4, 2, 3, 7, 5] = out313 :=
  of_decide_eq_true checkedBatch310.2.2.2.1

theorem checked314 : fastSearch 1 11 [6, 4, 2, 1, 0, 3, 7, 5] = out314 :=
  of_decide_eq_true checkedBatch310.2.2.2.2

def out315 : List Schedule := []

def out316 : List Schedule := []

def out317 : List Schedule := []

def out318 : List Schedule := []

def out319 : List Schedule := []

private theorem checkedBatch315 :
    (decide (fastSearch 1 10 [4, 1, 0, 2, 6, 7, 3, 5] = out315) = true) ∧
    (decide (fastSearch 1 10 [0, 1, 4, 7, 6, 2, 3, 5] = out316) = true) ∧
    (decide (fastSearch 1 10 [1, 0, 4, 7, 6, 2, 3, 5] = out317) = true) ∧
    (decide (fastSearch 1 10 [0, 4, 1, 7, 6, 2, 3, 5] = out318) = true) ∧
    (decide (fastSearch 1 10 [4, 1, 0, 7, 6, 2, 3, 5] = out319) = true) := by decide +kernel

theorem checked315 : fastSearch 1 10 [4, 1, 0, 2, 6, 7, 3, 5] = out315 :=
  of_decide_eq_true checkedBatch315.1

theorem checked316 : fastSearch 1 10 [0, 1, 4, 7, 6, 2, 3, 5] = out316 :=
  of_decide_eq_true checkedBatch315.2.1

theorem checked317 : fastSearch 1 10 [1, 0, 4, 7, 6, 2, 3, 5] = out317 :=
  of_decide_eq_true checkedBatch315.2.2.1

theorem checked318 : fastSearch 1 10 [0, 4, 1, 7, 6, 2, 3, 5] = out318 :=
  of_decide_eq_true checkedBatch315.2.2.2.1

theorem checked319 : fastSearch 1 10 [4, 1, 0, 7, 6, 2, 3, 5] = out319 :=
  of_decide_eq_true checkedBatch315.2.2.2.2

end MarkedDeterminantCoverage1
