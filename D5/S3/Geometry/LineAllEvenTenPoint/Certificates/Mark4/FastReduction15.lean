/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction15
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction15.checked300
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out300 : List Schedule := [[[[1], [0, 5], [6], [4], [2, 7], [3]], [[1, 5], [0, 6], [4], [7], [2], [3]], [[5], [1], [6], [0, 4, 7], [2], [3]], [[5], [1, 6, 7], [4], [0], [2], [3]], [[5], [7], [6], [1, 4], [0, 2, 3]], [[5, 7], [6], [4], [1, 3], [2], [0]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [0, 5], [6], [4], [2, 7], [3]], [[1, 5], [0, 6], [4], [7], [2], [3]], [[5], [1], [6], [0, 4, 7], [2], [3]], [[5], [1, 6], [7], [4], [0, 2], [3]], [[5], [6], [1, 7], [4], [2], [0, 3]], [[5, 6, 7], [1, 4], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

def out301 : List Schedule := [[[[1, 5], [0, 2, 4, 7], [6], [3]], [[5], [1, 7], [4], [2], [0, 6], [3]], [[5, 7], [1], [4], [2, 6], [0], [3]], [[7], [5], [1, 4, 6], [2], [0], [3]], [[7], [5, 6], [4], [1], [2], [0, 3]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

def out302 : List Schedule := []

private theorem checkedBatch300 :
    (decide (fastSearch 4 10 [1, 0, 5, 6, 4, 2, 7, 3] = out300) = true) ∧
    (decide (fastSearch 4 10 [1, 5, 0, 2, 4, 7, 6, 3] = out301) = true) ∧
    (decide (fastSearch 4 10 [1, 5, 0, 7, 6, 4, 2, 3] = out302) = true) ∧
    (decide (fastNext 4 [1, 0, 5, 2, 4, 6, 7, 3] = [[[1], [0], [5], [2, 4, 6], [7], [3]],
      [[1], [0, 5], [2], [4], [6, 7], [3]],
      [[1], [0, 5], [2, 4, 6, 7], [3]]]) = true) ∧
    (decide (fastNext 4 [1, 0, 2, 5, 4, 6, 3, 7] = [[[1], [0, 2, 5], [4], [6], [3], [7]],
      [[1], [0, 2, 5], [4, 6], [3], [7]],
      [[1], [0, 2], [5], [4], [6], [3, 7]],
      [[1], [0], [2, 5], [4], [6], [3, 7]]]) = true) := by decide +kernel

theorem checked300 : fastSearch 4 10 [1, 0, 5, 6, 4, 2, 7, 3] = out300 :=
  of_decide_eq_true checkedBatch300.1

theorem checked301 : fastSearch 4 10 [1, 5, 0, 2, 4, 7, 6, 3] = out301 :=
  of_decide_eq_true checkedBatch300.2.1

theorem checked302 : fastSearch 4 10 [1, 5, 0, 7, 6, 4, 2, 3] = out302 :=
  of_decide_eq_true checkedBatch300.2.2.1

theorem next303 : fastNext 4 [1, 0, 5, 2, 4, 6, 7, 3] = [[[1], [0], [5], [2, 4, 6], [7], [3]], [[1], [0, 5], [2], [4], [6, 7], [3]], [[1], [0, 5], [2, 4, 6, 7], [3]]] :=
  of_decide_eq_true checkedBatch300.2.2.2.1

theorem next304 : fastNext 4 [1, 0, 2, 5, 4, 6, 3, 7] = [[[1], [0, 2, 5], [4], [6], [3], [7]], [[1], [0, 2, 5], [4, 6], [3], [7]], [[1], [0, 2], [5], [4], [6], [3, 7]], [[1], [0], [2, 5], [4], [6], [3, 7]]] :=
  of_decide_eq_true checkedBatch300.2.2.2.2

def out305 : List Schedule := [[[[2], [6], [5], [0, 4], [1, 3, 7]], [[2, 6], [5], [4], [0, 7], [3], [1]], [[6], [2, 5], [4], [7], [0, 3], [1]], [[6], [5], [2, 4, 7], [3], [0], [1]], [[6], [5, 7], [4], [2, 3], [0], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]], [[[2], [6], [5], [0, 4], [1, 3, 7]], [[2, 6], [5], [4], [0, 7], [3], [1]], [[6], [2, 5], [4], [7], [0, 3], [1]], [[6], [5], [2, 4, 7], [3], [0], [1]], [[6], [5, 7], [4], [2], [3], [0, 1]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

def out306 : List Schedule := [[[[2], [5], [0, 6], [4], [3], [1, 7]], [[2, 5, 6], [0, 4], [3], [7], [1]], [[6], [5], [2], [4], [0, 3, 7], [1]], [[6], [5], [2, 4, 7], [3], [0], [1]], [[6], [5, 7], [4], [2, 3], [0], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]], [[[2], [5], [0, 6], [4], [3], [1, 7]], [[2, 5, 6], [0, 4], [3], [7], [1]], [[6], [5], [2], [4], [0, 3, 7], [1]], [[6], [5], [2, 4, 7], [3], [0], [1]], [[6], [5, 7], [4], [2], [3], [0, 1]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

def out307 : List Schedule := []

def out308 : List Schedule := []

def out309 : List Schedule := [[[[2], [0, 6], [5], [4], [1, 7], [3]], [[2, 6], [0, 5], [4], [7], [1], [3]], [[6], [2], [5], [0, 4, 7], [1], [3]], [[6], [2, 5, 7], [4], [0], [1], [3]], [[6], [7], [5], [2, 4], [0, 1, 3]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

private theorem checkedBatch305 :
    (decide (fastSearch 4 9 [2, 6, 5, 0, 4, 1, 3, 7] = out305) = true) ∧
    (decide (fastSearch 4 9 [2, 5, 0, 6, 4, 3, 1, 7] = out306) = true) ∧
    (decide (fastSearch 4 9 [2, 0, 6, 5, 4, 3, 1, 7] = out307) = true) ∧
    (decide (fastSearch 4 9 [2, 5, 0, 6, 4, 1, 7, 3] = out308) = true) ∧
    (decide (fastSearch 4 9 [2, 0, 6, 5, 4, 1, 7, 3] = out309) = true) := by decide +kernel

theorem checked305 : fastSearch 4 9 [2, 6, 5, 0, 4, 1, 3, 7] = out305 :=
  of_decide_eq_true checkedBatch305.1

theorem checked306 : fastSearch 4 9 [2, 5, 0, 6, 4, 3, 1, 7] = out306 :=
  of_decide_eq_true checkedBatch305.2.1

theorem checked307 : fastSearch 4 9 [2, 0, 6, 5, 4, 3, 1, 7] = out307 :=
  of_decide_eq_true checkedBatch305.2.2.1

theorem checked308 : fastSearch 4 9 [2, 5, 0, 6, 4, 1, 7, 3] = out308 :=
  of_decide_eq_true checkedBatch305.2.2.2.1

theorem checked309 : fastSearch 4 9 [2, 0, 6, 5, 4, 1, 7, 3] = out309 :=
  of_decide_eq_true checkedBatch305.2.2.2.2

def out310 : List Schedule := []

def out311 : List Schedule := []

def out313 : List Schedule := []

def out314 : List Schedule := []

private theorem checkedBatch310 :
    (decide (fastSearch 4 9 [2, 0, 5, 6, 4, 7, 3, 1] = out310) = true) ∧
    (decide (fastSearch 4 9 [2, 6, 5, 0, 4, 7, 3, 1] = out311) = true) ∧
    (decide (fastNext 4 [2, 0, 5, 6, 4, 1, 3, 7] = [[[2], [0, 5, 6], [4], [1], [3], [7]],
      [[2], [0, 5], [6], [4], [1, 3], [7]],
      [[2], [0], [5, 6], [4], [1, 3], [7]],
      [[2], [0, 5], [6], [4], [1], [3, 7]],
      [[2], [0], [5, 6], [4], [1], [3, 7]],
      [[2], [0], [5], [6], [4], [1, 3, 7]],
      [[2], [0, 5, 6], [4], [1, 3, 7]]]) = true) ∧
    (decide (fastSearch 4 9 [5, 2, 1, 0, 4, 6, 7, 3] = out313) = true) ∧
    (decide (fastSearch 4 9 [5, 2, 6, 4, 1, 0, 7, 3] = out314) = true) := by decide +kernel

theorem checked310 : fastSearch 4 9 [2, 0, 5, 6, 4, 7, 3, 1] = out310 :=
  of_decide_eq_true checkedBatch310.1

theorem checked311 : fastSearch 4 9 [2, 6, 5, 0, 4, 7, 3, 1] = out311 :=
  of_decide_eq_true checkedBatch310.2.1

theorem next312 : fastNext 4 [2, 0, 5, 6, 4, 1, 3, 7] = [[[2], [0, 5, 6], [4], [1], [3], [7]], [[2], [0, 5], [6], [4], [1, 3], [7]], [[2], [0], [5, 6], [4], [1, 3], [7]], [[2], [0, 5], [6], [4], [1], [3, 7]], [[2], [0], [5, 6], [4], [1], [3, 7]], [[2], [0], [5], [6], [4], [1, 3, 7]], [[2], [0, 5, 6], [4], [1, 3, 7]]] :=
  of_decide_eq_true checkedBatch310.2.2.1

theorem checked313 : fastSearch 4 9 [5, 2, 1, 0, 4, 6, 7, 3] = out313 :=
  of_decide_eq_true checkedBatch310.2.2.2.1

theorem checked314 : fastSearch 4 9 [5, 2, 6, 4, 1, 0, 7, 3] = out314 :=
  of_decide_eq_true checkedBatch310.2.2.2.2

def out315 : List Schedule := []

def out316 : List Schedule := []

def out317 : List Schedule := []

def out318 : List Schedule := []

def out319 : List Schedule := []

private theorem checkedBatch315 :
    (decide (fastSearch 4 9 [5, 2, 0, 1, 4, 7, 6, 3] = out315) = true) ∧
    (decide (fastSearch 4 9 [2, 5, 1, 0, 4, 7, 6, 3] = out316) = true) ∧
    (decide (fastSearch 4 9 [5, 2, 4, 1, 0, 7, 6, 3] = out317) = true) ∧
    (decide (fastSearch 4 9 [5, 2, 1, 0, 7, 6, 4, 3] = out318) = true) ∧
    (decide (fastSearch 4 9 [5, 2, 0, 7, 6, 4, 1, 3] = out319) = true) := by decide +kernel

theorem checked315 : fastSearch 4 9 [5, 2, 0, 1, 4, 7, 6, 3] = out315 :=
  of_decide_eq_true checkedBatch315.1

theorem checked316 : fastSearch 4 9 [2, 5, 1, 0, 4, 7, 6, 3] = out316 :=
  of_decide_eq_true checkedBatch315.2.1

theorem checked317 : fastSearch 4 9 [5, 2, 4, 1, 0, 7, 6, 3] = out317 :=
  of_decide_eq_true checkedBatch315.2.2.1

theorem checked318 : fastSearch 4 9 [5, 2, 1, 0, 7, 6, 4, 3] = out318 :=
  of_decide_eq_true checkedBatch315.2.2.2.1

theorem checked319 : fastSearch 4 9 [5, 2, 0, 7, 6, 4, 1, 3] = out319 :=
  of_decide_eq_true checkedBatch315.2.2.2.2

end MarkedDeterminantCoverage4
