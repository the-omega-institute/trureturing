/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction15
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction15.checked300
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out300 : List Schedule := []

def out302 : List Schedule := [[[[5], [2], [0], [3], [1, 4, 6], [7]], [[5], [2], [0, 3, 6], [4], [1], [7]], [[5], [2, 6], [3], [0], [4], [1, 7]], [[5], [6], [2], [3], [0, 4, 7], [1]], [[5], [6], [2, 3, 7], [4], [0], [1]], [[5], [6], [7], [3], [2, 4], [0, 1]], [[5, 6, 7], [3, 4], [2], [1], [0]]], [[[5], [2], [0], [3], [1, 4, 6], [7]], [[5], [2], [0, 3, 6], [4], [1], [7]], [[5], [2], [6], [3], [0, 4], [1, 7]], [[5], [2, 6], [3], [4], [0, 7], [1]], [[5], [6], [2, 3, 4, 7], [0, 1]], [[5, 6, 7], [4], [3], [2], [1], [0]]]]

def out303 : List Schedule := []

def out304 : List Schedule := [[[[5], [2], [0, 3, 6], [4], [1], [7]], [[5], [2, 6], [3], [0], [4], [1, 7]], [[5], [6], [2], [3], [0, 4, 7], [1]], [[5], [6], [2, 3, 7], [4], [0], [1]], [[5], [6], [7], [3], [2, 4], [0, 1]], [[5, 6, 7], [3, 4], [2], [1], [0]]], [[[5], [2], [0, 3, 6], [4], [1], [7]], [[5], [2], [6], [3], [0, 4], [1, 7]], [[5], [2, 6], [3], [4], [0, 7], [1]], [[5], [6], [2, 3, 4, 7], [0, 1]], [[5, 6, 7], [4], [3], [2], [1], [0]]]]

private theorem checkedBatch300 :
    (decide (fastSearch 3 12 [1, 5, 3, 2, 0, 7, 6, 4] = out300) = true) ∧
    (decide (fastNext 3 [1, 0, 2, 3, 5, 4, 6, 7] = [[[1], [0], [2, 3, 5], [4], [6], [7]],
      [[1], [0, 2], [3], [5], [4, 6], [7]],
      [[1], [0, 2, 3, 5], [4, 6], [7]],
      [[1], [0, 2], [3], [5], [4], [6, 7]],
      [[1], [0, 2, 3, 5], [4], [6, 7]],
      [[1], [0], [2], [3], [5], [4, 6, 7]],
      [[1], [0], [2, 3], [5], [4, 6, 7]],
      [[1], [0, 2, 3], [5], [4, 6, 7]],
      [[1], [0], [2], [3, 5], [4, 6, 7]],
      [[1], [0], [2, 3, 5], [4, 6, 7]],
      [[1], [0, 2, 3, 5], [4, 6, 7]]]) = true) ∧
    (decide (fastSearch 3 11 [5, 2, 0, 3, 1, 4, 6, 7] = out302) = true) ∧
    (decide (fastSearch 3 9 [2, 5, 4, 3, 0, 6, 1, 7] = out303) = true) ∧
    (decide (fastSearch 3 9 [5, 2, 0, 3, 6, 4, 1, 7] = out304) = true) := by decide +kernel

theorem checked300 : fastSearch 3 12 [1, 5, 3, 2, 0, 7, 6, 4] = out300 :=
  of_decide_eq_true checkedBatch300.1

theorem next301 : fastNext 3 [1, 0, 2, 3, 5, 4, 6, 7] = [[[1], [0], [2, 3, 5], [4], [6], [7]], [[1], [0, 2], [3], [5], [4, 6], [7]], [[1], [0, 2, 3, 5], [4, 6], [7]], [[1], [0, 2], [3], [5], [4], [6, 7]], [[1], [0, 2, 3, 5], [4], [6, 7]], [[1], [0], [2], [3], [5], [4, 6, 7]], [[1], [0], [2, 3], [5], [4, 6, 7]], [[1], [0, 2, 3], [5], [4, 6, 7]], [[1], [0], [2], [3, 5], [4, 6, 7]], [[1], [0], [2, 3, 5], [4, 6, 7]], [[1], [0, 2, 3, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch300.2.1

theorem checked302 : fastSearch 3 11 [5, 2, 0, 3, 1, 4, 6, 7] = out302 :=
  of_decide_eq_true checkedBatch300.2.2.1

theorem checked303 : fastSearch 3 9 [2, 5, 4, 3, 0, 6, 1, 7] = out303 :=
  of_decide_eq_true checkedBatch300.2.2.2.1

theorem checked304 : fastSearch 3 9 [5, 2, 0, 3, 6, 4, 1, 7] = out304 :=
  of_decide_eq_true checkedBatch300.2.2.2.2

def out305 : List Schedule := [[[[5], [2, 6], [4], [3], [0], [1, 7]], [[5], [6], [2, 4], [3], [0, 7], [1]], [[5], [6], [4], [2, 3, 7], [0], [1]], [[5], [6], [4, 7], [3], [2], [0, 1]], [[5, 6, 7], [4], [3], [2], [1], [0]]]]

def out306 : List Schedule := []

def out307 : List Schedule := []

def out308 : List Schedule := [[[[2], [5], [0, 3, 6], [4], [7], [1]], [[2, 5], [6], [3], [0, 4], [7], [1]], [[5], [2, 6], [3], [4], [0, 7], [1]], [[5], [6], [2, 3, 4, 7], [0, 1]], [[5, 6, 7], [4], [3], [2], [1], [0]]]]

def out309 : List Schedule := []

private theorem checkedBatch305 :
    (decide (fastSearch 3 9 [5, 2, 6, 4, 3, 0, 1, 7] = out305) = true) ∧
    (decide (fastSearch 3 9 [5, 2, 0, 3, 4, 6, 7, 1] = out306) = true) ∧
    (decide (fastSearch 3 9 [5, 2, 4, 3, 0, 6, 7, 1] = out307) = true) ∧
    (decide (fastSearch 3 9 [2, 5, 0, 3, 6, 4, 7, 1] = out308) = true) ∧
    (decide (fastSearch 3 9 [5, 2, 3, 0, 6, 4, 7, 1] = out309) = true) := by decide +kernel

theorem checked305 : fastSearch 3 9 [5, 2, 6, 4, 3, 0, 1, 7] = out305 :=
  of_decide_eq_true checkedBatch305.1

theorem checked306 : fastSearch 3 9 [5, 2, 0, 3, 4, 6, 7, 1] = out306 :=
  of_decide_eq_true checkedBatch305.2.1

theorem checked307 : fastSearch 3 9 [5, 2, 4, 3, 0, 6, 7, 1] = out307 :=
  of_decide_eq_true checkedBatch305.2.2.1

theorem checked308 : fastSearch 3 9 [2, 5, 0, 3, 6, 4, 7, 1] = out308 :=
  of_decide_eq_true checkedBatch305.2.2.2.1

theorem checked309 : fastSearch 3 9 [5, 2, 3, 0, 6, 4, 7, 1] = out309 :=
  of_decide_eq_true checkedBatch305.2.2.2.2

def out310 : List Schedule := []

def out311 : List Schedule := []

def out312 : List Schedule := []

def out314 : List Schedule := []

private theorem checkedBatch310 :
    (decide (fastSearch 3 9 [5, 2, 0, 6, 4, 3, 7, 1] = out310) = true) ∧
    (decide (fastSearch 3 9 [2, 5, 6, 4, 3, 0, 7, 1] = out311) = true) ∧
    (decide (fastSearch 3 9 [5, 2, 6, 4, 3, 0, 7, 1] = out312) = true) ∧
    (decide (fastNext 3 [2, 5, 0, 3, 4, 6, 1, 7] = [[[2], [5], [0, 3, 4], [6], [1], [7]],
      [[2, 5], [0], [3], [4, 6], [1], [7]],
      [[2, 5], [0, 3, 4, 6], [1], [7]],
      [[2, 5], [0], [3], [4], [6], [1, 7]],
      [[2, 5], [0, 3, 4], [6], [1, 7]],
      [[2], [5], [0], [3], [4, 6], [1, 7]],
      [[2, 5], [0, 3], [4, 6], [1, 7]],
      [[2, 5], [0], [3, 4, 6], [1, 7]],
      [[2], [5], [0, 3, 4, 6], [1, 7]],
      [[2, 5], [0, 3, 4, 6], [1, 7]]]) = true) ∧
    (decide (fastSearch 3 10 [2, 5, 0, 3, 4, 1, 7, 6] = out314) = true) := by decide +kernel

theorem checked310 : fastSearch 3 9 [5, 2, 0, 6, 4, 3, 7, 1] = out310 :=
  of_decide_eq_true checkedBatch310.1

theorem checked311 : fastSearch 3 9 [2, 5, 6, 4, 3, 0, 7, 1] = out311 :=
  of_decide_eq_true checkedBatch310.2.1

theorem checked312 : fastSearch 3 9 [5, 2, 6, 4, 3, 0, 7, 1] = out312 :=
  of_decide_eq_true checkedBatch310.2.2.1

theorem next313 : fastNext 3 [2, 5, 0, 3, 4, 6, 1, 7] = [[[2], [5], [0, 3, 4], [6], [1], [7]], [[2, 5], [0], [3], [4, 6], [1], [7]], [[2, 5], [0, 3, 4, 6], [1], [7]], [[2, 5], [0], [3], [4], [6], [1, 7]], [[2, 5], [0, 3, 4], [6], [1, 7]], [[2], [5], [0], [3], [4, 6], [1, 7]], [[2, 5], [0, 3], [4, 6], [1, 7]], [[2, 5], [0], [3, 4, 6], [1, 7]], [[2], [5], [0, 3, 4, 6], [1, 7]], [[2, 5], [0, 3, 4, 6], [1, 7]]] :=
  of_decide_eq_true checkedBatch310.2.2.2.1

theorem checked314 : fastSearch 3 10 [2, 5, 0, 3, 4, 1, 7, 6] = out314 :=
  of_decide_eq_true checkedBatch310.2.2.2.2

def out315 : List Schedule := [[[[2], [0, 5], [3], [4, 7], [6], [1]], [[2], [5], [0, 3, 7], [4], [6], [1]], [[2, 5], [7], [3], [0, 4], [6], [1]], [[5], [2, 7], [3], [4], [0, 6], [1]], [[5, 7], [2, 3, 4, 6], [0], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]]]

def out316 : List Schedule := []

def out318 : List Schedule := [[[[5], [0, 2], [3], [4, 6], [1], [7]], [[5], [2], [0, 3, 6], [4], [1], [7]], [[5], [2, 6], [3], [0], [4], [1, 7]], [[5], [6], [2], [3], [0, 4, 7], [1]], [[5], [6], [2, 3, 7], [4], [0], [1]], [[5], [6], [7], [3], [2, 4], [0, 1]], [[5, 6, 7], [3, 4], [2], [1], [0]]], [[[5], [0, 2], [3], [4, 6], [1], [7]], [[5], [2], [0, 3, 6], [4], [1], [7]], [[5], [2], [6], [3], [0, 4], [1, 7]], [[5], [2, 6], [3], [4], [0, 7], [1]], [[5], [6], [2, 3, 4, 7], [0, 1]], [[5, 6, 7], [4], [3], [2], [1], [0]]]]

def out319 : List Schedule := []

private theorem checkedBatch315 :
    (decide (fastSearch 3 10 [2, 0, 5, 3, 4, 7, 6, 1] = out315) = true) ∧
    (decide (fastSearch 3 10 [2, 0, 5, 4, 3, 7, 6, 1] = out316) = true) ∧
    (decide (fastNext 3 [2, 0, 5, 3, 4, 1, 6, 7] = [[[2], [0, 5], [3], [4], [1, 6], [7]],
      [[2], [0, 5], [3], [4], [1], [6, 7]],
      [[2], [0], [5], [3], [4], [1, 6, 7]],
      [[2], [0], [5], [3, 4], [1, 6, 7]]]) = true) ∧
    (decide (fastSearch 3 10 [5, 0, 2, 3, 4, 6, 1, 7] = out318) = true) ∧
    (decide (fastSearch 3 10 [5, 0, 4, 3, 2, 6, 1, 7] = out319) = true) := by decide +kernel

theorem checked315 : fastSearch 3 10 [2, 0, 5, 3, 4, 7, 6, 1] = out315 :=
  of_decide_eq_true checkedBatch315.1

theorem checked316 : fastSearch 3 10 [2, 0, 5, 4, 3, 7, 6, 1] = out316 :=
  of_decide_eq_true checkedBatch315.2.1

theorem next317 : fastNext 3 [2, 0, 5, 3, 4, 1, 6, 7] = [[[2], [0, 5], [3], [4], [1, 6], [7]], [[2], [0, 5], [3], [4], [1], [6, 7]], [[2], [0], [5], [3], [4], [1, 6, 7]], [[2], [0], [5], [3, 4], [1, 6, 7]]] :=
  of_decide_eq_true checkedBatch315.2.2.1

theorem checked318 : fastSearch 3 10 [5, 0, 2, 3, 4, 6, 1, 7] = out318 :=
  of_decide_eq_true checkedBatch315.2.2.2.1

theorem checked319 : fastSearch 3 10 [5, 0, 4, 3, 2, 6, 1, 7] = out319 :=
  of_decide_eq_true checkedBatch315.2.2.2.2

end MarkedDeterminantCoverage3
