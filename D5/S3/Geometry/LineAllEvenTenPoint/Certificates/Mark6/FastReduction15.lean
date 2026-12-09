/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction15
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction15.checked300
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out300 : List Schedule := []

def out301 : List Schedule := []

def out302 : List Schedule := []

def out303 : List Schedule := []

def out304 : List Schedule := []

private theorem checkedBatch300 :
    (decide (fastSearch 6 11 [4, 0, 1, 5, 3, 2, 6, 7] = out300) = true) ∧
    (decide (fastSearch 6 11 [0, 4, 5, 3, 1, 2, 6, 7] = out301) = true) ∧
    (decide (fastSearch 6 11 [0, 4, 5, 3, 1, 6, 2, 7] = out302) = true) ∧
    (decide (fastSearch 6 11 [0, 4, 5, 3, 1, 2, 7, 6] = out303) = true) ∧
    (decide (fastSearch 6 11 [0, 4, 1, 3, 5, 7, 6, 2] = out304) = true) := by decide +kernel

theorem checked300 : fastSearch 6 11 [4, 0, 1, 5, 3, 2, 6, 7] = out300 :=
  of_decide_eq_true checkedBatch300.1

theorem checked301 : fastSearch 6 11 [0, 4, 5, 3, 1, 2, 6, 7] = out301 :=
  of_decide_eq_true checkedBatch300.2.1

theorem checked302 : fastSearch 6 11 [0, 4, 5, 3, 1, 6, 2, 7] = out302 :=
  of_decide_eq_true checkedBatch300.2.2.1

theorem checked303 : fastSearch 6 11 [0, 4, 5, 3, 1, 2, 7, 6] = out303 :=
  of_decide_eq_true checkedBatch300.2.2.2.1

theorem checked304 : fastSearch 6 11 [0, 4, 1, 3, 5, 7, 6, 2] = out304 :=
  of_decide_eq_true checkedBatch300.2.2.2.2

def out305 : List Schedule := []

def out306 : List Schedule := []

def out307 : List Schedule := []

def out308 : List Schedule := []

private theorem checkedBatch305 :
    (decide (fastSearch 6 11 [4, 0, 3, 1, 5, 7, 6, 2] = out305) = true) ∧
    (decide (fastSearch 6 11 [4, 0, 1, 5, 3, 7, 6, 2] = out306) = true) ∧
    (decide (fastSearch 6 11 [0, 4, 5, 3, 1, 7, 6, 2] = out307) = true) ∧
    (decide (fastSearch 6 11 [4, 0, 5, 3, 1, 7, 6, 2] = out308) = true) ∧
    (decide (fastNext 6 [0, 4, 1, 3, 5, 2, 6, 7] = [[[0, 4], [1, 3], [5], [2], [6], [7]],
      [[0, 4], [1], [3, 5], [2], [6], [7]],
      [[0], [4], [1, 3, 5], [2], [6], [7]],
      [[0], [4], [1, 3, 5], [2, 6], [7]],
      [[0], [4], [1, 3, 5], [2], [6, 7]],
      [[0], [4], [1], [3], [5], [2, 6, 7]],
      [[0, 4], [1, 3], [5], [2, 6, 7]],
      [[0, 4], [1], [3, 5], [2, 6, 7]],
      [[0], [4], [1, 3, 5], [2, 6, 7]],
      [[0, 4], [1, 3, 5], [2, 6, 7]]]) = true) := by decide +kernel

theorem checked305 : fastSearch 6 11 [4, 0, 3, 1, 5, 7, 6, 2] = out305 :=
  of_decide_eq_true checkedBatch305.1

theorem checked306 : fastSearch 6 11 [4, 0, 1, 5, 3, 7, 6, 2] = out306 :=
  of_decide_eq_true checkedBatch305.2.1

theorem checked307 : fastSearch 6 11 [0, 4, 5, 3, 1, 7, 6, 2] = out307 :=
  of_decide_eq_true checkedBatch305.2.2.1

theorem checked308 : fastSearch 6 11 [4, 0, 5, 3, 1, 7, 6, 2] = out308 :=
  of_decide_eq_true checkedBatch305.2.2.2.1

theorem next309 : fastNext 6 [0, 4, 1, 3, 5, 2, 6, 7] = [[[0, 4], [1, 3], [5], [2], [6], [7]], [[0, 4], [1], [3, 5], [2], [6], [7]], [[0], [4], [1, 3, 5], [2], [6], [7]], [[0], [4], [1, 3, 5], [2, 6], [7]], [[0], [4], [1, 3, 5], [2], [6, 7]], [[0], [4], [1], [3], [5], [2, 6, 7]], [[0, 4], [1, 3], [5], [2, 6, 7]], [[0, 4], [1], [3, 5], [2, 6, 7]], [[0], [4], [1, 3, 5], [2, 6, 7]], [[0, 4], [1, 3, 5], [2, 6, 7]]] :=
  of_decide_eq_true checkedBatch305.2.2.2.2

def out310 : List Schedule := []

def out311 : List Schedule := []

def out312 : List Schedule := []

def out313 : List Schedule := []

def out314 : List Schedule := []

private theorem checkedBatch310 :
    (decide (fastSearch 6 12 [4, 1, 0, 3, 2, 6, 5, 7] = out310) = true) ∧
    (decide (fastSearch 6 12 [4, 1, 0, 3, 6, 5, 2, 7] = out311) = true) ∧
    (decide (fastSearch 6 12 [4, 1, 0, 3, 2, 5, 7, 6] = out312) = true) ∧
    (decide (fastSearch 6 12 [0, 1, 4, 3, 2, 7, 6, 5] = out313) = true) ∧
    (decide (fastSearch 6 12 [4, 1, 0, 3, 2, 7, 6, 5] = out314) = true) := by decide +kernel

theorem checked310 : fastSearch 6 12 [4, 1, 0, 3, 2, 6, 5, 7] = out310 :=
  of_decide_eq_true checkedBatch310.1

theorem checked311 : fastSearch 6 12 [4, 1, 0, 3, 6, 5, 2, 7] = out311 :=
  of_decide_eq_true checkedBatch310.2.1

theorem checked312 : fastSearch 6 12 [4, 1, 0, 3, 2, 5, 7, 6] = out312 :=
  of_decide_eq_true checkedBatch310.2.2.1

theorem checked313 : fastSearch 6 12 [0, 1, 4, 3, 2, 7, 6, 5] = out313 :=
  of_decide_eq_true checkedBatch310.2.2.2.1

theorem checked314 : fastSearch 6 12 [4, 1, 0, 3, 2, 7, 6, 5] = out314 :=
  of_decide_eq_true checkedBatch310.2.2.2.2

def out315 : List Schedule := []

def out316 : List Schedule := []

def out317 : List Schedule := []

def out319 : List Schedule := []

private theorem checkedBatch315 :
    (decide (fastSearch 6 12 [1, 0, 4, 3, 7, 6, 5, 2] = out315) = true) ∧
    (decide (fastSearch 6 12 [0, 4, 1, 3, 7, 6, 5, 2] = out316) = true) ∧
    (decide (fastSearch 6 12 [4, 1, 0, 3, 7, 6, 5, 2] = out317) = true) ∧
    (decide (fastNext 6 [0, 1, 4, 3, 2, 5, 6, 7] = [[[0, 1, 4], [3], [2], [5], [6], [7]],
      [[0, 1], [4], [3], [2, 5], [6], [7]],
      [[0], [1, 4], [3], [2, 5], [6], [7]],
      [[0, 1, 4], [3], [2], [5, 6], [7]],
      [[0, 1, 4], [3], [2, 5, 6], [7]],
      [[0, 1, 4], [3], [2], [5], [6, 7]],
      [[0], [1], [4], [3], [2], [5, 6, 7]],
      [[0, 1, 4], [3], [2], [5, 6, 7]],
      [[0, 1], [4], [3], [2, 5, 6, 7]],
      [[0], [1, 4], [3], [2, 5, 6, 7]],
      [[0, 1, 4], [3], [2, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 13 [4, 3, 2, 1, 0, 5, 6, 7] = out319) = true) := by decide +kernel

theorem checked315 : fastSearch 6 12 [1, 0, 4, 3, 7, 6, 5, 2] = out315 :=
  of_decide_eq_true checkedBatch315.1

theorem checked316 : fastSearch 6 12 [0, 4, 1, 3, 7, 6, 5, 2] = out316 :=
  of_decide_eq_true checkedBatch315.2.1

theorem checked317 : fastSearch 6 12 [4, 1, 0, 3, 7, 6, 5, 2] = out317 :=
  of_decide_eq_true checkedBatch315.2.2.1

theorem next318 : fastNext 6 [0, 1, 4, 3, 2, 5, 6, 7] = [[[0, 1, 4], [3], [2], [5], [6], [7]], [[0, 1], [4], [3], [2, 5], [6], [7]], [[0], [1, 4], [3], [2, 5], [6], [7]], [[0, 1, 4], [3], [2], [5, 6], [7]], [[0, 1, 4], [3], [2, 5, 6], [7]], [[0, 1, 4], [3], [2], [5], [6, 7]], [[0], [1], [4], [3], [2], [5, 6, 7]], [[0, 1, 4], [3], [2], [5, 6, 7]], [[0, 1], [4], [3], [2, 5, 6, 7]], [[0], [1, 4], [3], [2, 5, 6, 7]], [[0, 1, 4], [3], [2, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch315.2.2.2.1

theorem checked319 : fastSearch 6 13 [4, 3, 2, 1, 0, 5, 6, 7] = out319 :=
  of_decide_eq_true checkedBatch315.2.2.2.2

end MarkedDeterminantCoverage6
