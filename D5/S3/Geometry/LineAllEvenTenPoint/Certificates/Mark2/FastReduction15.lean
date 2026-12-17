/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction15
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction15.checked300
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out300 : List Schedule := []

def out301 : List Schedule := []

def out302 : List Schedule := []

def out303 : List Schedule := []

def out304 : List Schedule := []

private theorem checkedBatch300 :
    (decide (fastSearch 2 10 [1, 4, 0, 2, 7, 6, 5, 3] = out300) = true) ∧
    (decide (fastSearch 2 10 [4, 1, 2, 0, 7, 6, 5, 3] = out301) = true) ∧
    (decide (fastSearch 2 10 [4, 1, 0, 7, 6, 2, 5, 3] = out302) = true) ∧
    (decide (fastSearch 2 10 [1, 4, 7, 6, 2, 0, 5, 3] = out303) = true) ∧
    (decide (fastSearch 2 10 [4, 1, 7, 6, 2, 0, 5, 3] = out304) = true) := by decide +kernel

theorem checked300 : fastSearch 2 10 [1, 4, 0, 2, 7, 6, 5, 3] = out300 :=
  of_decide_eq_true checkedBatch300.1

theorem checked301 : fastSearch 2 10 [4, 1, 2, 0, 7, 6, 5, 3] = out301 :=
  of_decide_eq_true checkedBatch300.2.1

theorem checked302 : fastSearch 2 10 [4, 1, 0, 7, 6, 2, 5, 3] = out302 :=
  of_decide_eq_true checkedBatch300.2.2.1

theorem checked303 : fastSearch 2 10 [1, 4, 7, 6, 2, 0, 5, 3] = out303 :=
  of_decide_eq_true checkedBatch300.2.2.2.1

theorem checked304 : fastSearch 2 10 [4, 1, 7, 6, 2, 0, 5, 3] = out304 :=
  of_decide_eq_true checkedBatch300.2.2.2.2

def out307 : List Schedule := []

def out308 : List Schedule := []

def out309 : List Schedule := []

private theorem checkedBatch305 :
    (decide (fastNext 2 [1, 4, 0, 2, 6, 7, 3, 5] = [[[1], [4], [0, 2, 6], [7], [3], [5]],
      [[1, 4], [0], [2], [6, 7], [3], [5]],
      [[1, 4], [0, 2, 6, 7], [3], [5]],
      [[1, 4], [0], [2], [6], [7], [3, 5]],
      [[1, 4], [0, 2, 6], [7], [3, 5]],
      [[1], [4], [0], [2], [6, 7], [3, 5]],
      [[1, 4], [0, 2], [6, 7], [3, 5]],
      [[1, 4], [0], [2, 6, 7], [3, 5]],
      [[1], [4], [0, 2, 6, 7], [3, 5]],
      [[1, 4], [0, 2, 6, 7], [3, 5]]]) = true) ∧
    (decide (fastNext 2 [1, 0, 4, 2, 6, 3, 7, 5] = [[[1], [0, 4], [2], [6], [3, 7], [5]]]) = true) ∧
    (decide (fastSearch 2 11 [4, 0, 2, 6, 1, 3, 7, 5] = out307) = true) ∧
    (decide (fastSearch 2 11 [4, 0, 2, 1, 6, 7, 3, 5] = out308) = true) ∧
    (decide (fastSearch 2 11 [0, 4, 2, 6, 1, 7, 3, 5] = out309) = true) := by decide +kernel

theorem next305 : fastNext 2 [1, 4, 0, 2, 6, 7, 3, 5] = [[[1], [4], [0, 2, 6], [7], [3], [5]], [[1, 4], [0], [2], [6, 7], [3], [5]], [[1, 4], [0, 2, 6, 7], [3], [5]], [[1, 4], [0], [2], [6], [7], [3, 5]], [[1, 4], [0, 2, 6], [7], [3, 5]], [[1], [4], [0], [2], [6, 7], [3, 5]], [[1, 4], [0, 2], [6, 7], [3, 5]], [[1, 4], [0], [2, 6, 7], [3, 5]], [[1], [4], [0, 2, 6, 7], [3, 5]], [[1, 4], [0, 2, 6, 7], [3, 5]]] :=
  of_decide_eq_true checkedBatch305.1

theorem next306 : fastNext 2 [1, 0, 4, 2, 6, 3, 7, 5] = [[[1], [0, 4], [2], [6], [3, 7], [5]]] :=
  of_decide_eq_true checkedBatch305.2.1

theorem checked307 : fastSearch 2 11 [4, 0, 2, 6, 1, 3, 7, 5] = out307 :=
  of_decide_eq_true checkedBatch305.2.2.1

theorem checked308 : fastSearch 2 11 [4, 0, 2, 1, 6, 7, 3, 5] = out308 :=
  of_decide_eq_true checkedBatch305.2.2.2.1

theorem checked309 : fastSearch 2 11 [0, 4, 2, 6, 1, 7, 3, 5] = out309 :=
  of_decide_eq_true checkedBatch305.2.2.2.2

def out311 : List Schedule := []

def out313 : List Schedule := []

def out314 : List Schedule := []

private theorem checkedBatch310 :
    (decide (fastNext 2 [0, 4, 2, 1, 6, 3, 7, 5] = [[[0, 4], [2], [1, 6], [3], [7], [5]],
      [[0, 4], [2], [1], [6], [3, 7], [5]],
      [[0], [4], [2], [1, 6], [3, 7], [5]]]) = true) ∧
    (decide (fastSearch 2 12 [4, 2, 1, 0, 6, 3, 7, 5] = out311) = true) ∧
    (decide (fastNext 2 [0, 1, 2, 4, 3, 6, 5, 7] = [[[0], [1, 2, 4], [3], [6], [5], [7]],
      [[0, 1], [2], [4], [3, 6], [5], [7]],
      [[0, 1, 2, 4], [3, 6], [5], [7]],
      [[0, 1], [2], [4], [3], [6], [5, 7]],
      [[0, 1, 2, 4], [3], [6], [5, 7]],
      [[0], [1], [2], [4], [3, 6], [5, 7]],
      [[0, 1, 2], [4], [3, 6], [5, 7]],
      [[0, 1], [2, 4], [3, 6], [5, 7]],
      [[0], [1, 2, 4], [3, 6], [5, 7]],
      [[0, 1, 2, 4], [3, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 2 10 [2, 4, 6, 1, 3, 0, 5, 7] = out313) = true) ∧
    (decide (fastSearch 2 10 [2, 4, 6, 1, 0, 5, 3, 7] = out314) = true) := by decide +kernel

theorem next310 : fastNext 2 [0, 4, 2, 1, 6, 3, 7, 5] = [[[0, 4], [2], [1, 6], [3], [7], [5]], [[0, 4], [2], [1], [6], [3, 7], [5]], [[0], [4], [2], [1, 6], [3, 7], [5]]] :=
  of_decide_eq_true checkedBatch310.1

theorem checked311 : fastSearch 2 12 [4, 2, 1, 0, 6, 3, 7, 5] = out311 :=
  of_decide_eq_true checkedBatch310.2.1

theorem next312 : fastNext 2 [0, 1, 2, 4, 3, 6, 5, 7] = [[[0], [1, 2, 4], [3], [6], [5], [7]], [[0, 1], [2], [4], [3, 6], [5], [7]], [[0, 1, 2, 4], [3, 6], [5], [7]], [[0, 1], [2], [4], [3], [6], [5, 7]], [[0, 1, 2, 4], [3], [6], [5, 7]], [[0], [1], [2], [4], [3, 6], [5, 7]], [[0, 1, 2], [4], [3, 6], [5, 7]], [[0, 1], [2, 4], [3, 6], [5, 7]], [[0], [1, 2, 4], [3, 6], [5, 7]], [[0, 1, 2, 4], [3, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch310.2.2.1

theorem checked313 : fastSearch 2 10 [2, 4, 6, 1, 3, 0, 5, 7] = out313 :=
  of_decide_eq_true checkedBatch310.2.2.2.1

theorem checked314 : fastSearch 2 10 [2, 4, 6, 1, 0, 5, 3, 7] = out314 :=
  of_decide_eq_true checkedBatch310.2.2.2.2

def out315 : List Schedule := []

def out316 : List Schedule := []

def out317 : List Schedule := []

def out318 : List Schedule := []

def out319 : List Schedule := []

private theorem checkedBatch315 :
    (decide (fastSearch 2 10 [2, 4, 1, 6, 5, 3, 0, 7] = out315) = true) ∧
    (decide (fastSearch 2 10 [4, 2, 1, 6, 5, 3, 0, 7] = out316) = true) ∧
    (decide (fastSearch 2 10 [2, 4, 6, 1, 0, 3, 7, 5] = out317) = true) ∧
    (decide (fastSearch 2 10 [2, 4, 1, 6, 3, 0, 7, 5] = out318) = true) ∧
    (decide (fastSearch 2 10 [4, 2, 6, 1, 3, 0, 7, 5] = out319) = true) := by decide +kernel

theorem checked315 : fastSearch 2 10 [2, 4, 1, 6, 5, 3, 0, 7] = out315 :=
  of_decide_eq_true checkedBatch315.1

theorem checked316 : fastSearch 2 10 [4, 2, 1, 6, 5, 3, 0, 7] = out316 :=
  of_decide_eq_true checkedBatch315.2.1

theorem checked317 : fastSearch 2 10 [2, 4, 6, 1, 0, 3, 7, 5] = out317 :=
  of_decide_eq_true checkedBatch315.2.2.1

theorem checked318 : fastSearch 2 10 [2, 4, 1, 6, 3, 0, 7, 5] = out318 :=
  of_decide_eq_true checkedBatch315.2.2.2.1

theorem checked319 : fastSearch 2 10 [4, 2, 6, 1, 3, 0, 7, 5] = out319 :=
  of_decide_eq_true checkedBatch315.2.2.2.2

end MarkedDeterminantCoverage2
