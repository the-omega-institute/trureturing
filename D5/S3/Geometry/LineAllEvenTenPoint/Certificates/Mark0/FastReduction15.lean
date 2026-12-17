/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction15
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction15.checked300
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out300 : List Schedule := []

def out301 : List Schedule := []

def out302 : List Schedule := []

def out303 : List Schedule := []

private theorem checkedBatch300 :
    (decide (fastSearch 0 10 [2, 0, 3, 6, 5, 7, 4, 1] = out300) = true) ∧
    (decide (fastSearch 0 10 [3, 2, 0, 6, 5, 7, 4, 1] = out301) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 3, 2, 5, 7, 4, 1] = out302) = true) ∧
    (decide (fastSearch 0 10 [6, 3, 2, 0, 5, 7, 4, 1] = out303) = true) ∧
    (decide (fastNext 0 [0, 2, 3, 6, 5, 1, 4, 7] = [[[0], [2, 3, 6], [5], [1], [4], [7]],
      [[0], [2, 3], [6], [5], [1, 4], [7]],
      [[0], [2], [3, 6], [5], [1, 4], [7]],
      [[0, 2, 3, 6], [5], [1, 4], [7]],
      [[0], [2, 3], [6], [5], [1], [4, 7]],
      [[0], [2], [3, 6], [5], [1], [4, 7]],
      [[0, 2, 3, 6], [5], [1], [4, 7]],
      [[0], [2], [3], [6], [5], [1, 4, 7]],
      [[0, 2], [3], [6], [5], [1, 4, 7]],
      [[0, 2, 3], [6], [5], [1, 4, 7]],
      [[0], [2, 3, 6], [5], [1, 4, 7]],
      [[0, 2, 3, 6], [5], [1, 4, 7]]]) = true) := by decide +kernel

theorem checked300 : fastSearch 0 10 [2, 0, 3, 6, 5, 7, 4, 1] = out300 :=
  of_decide_eq_true checkedBatch300.1

theorem checked301 : fastSearch 0 10 [3, 2, 0, 6, 5, 7, 4, 1] = out301 :=
  of_decide_eq_true checkedBatch300.2.1

theorem checked302 : fastSearch 0 10 [0, 6, 3, 2, 5, 7, 4, 1] = out302 :=
  of_decide_eq_true checkedBatch300.2.2.1

theorem checked303 : fastSearch 0 10 [6, 3, 2, 0, 5, 7, 4, 1] = out303 :=
  of_decide_eq_true checkedBatch300.2.2.2.1

theorem next304 : fastNext 0 [0, 2, 3, 6, 5, 1, 4, 7] = [[[0], [2, 3, 6], [5], [1], [4], [7]], [[0], [2, 3], [6], [5], [1, 4], [7]], [[0], [2], [3, 6], [5], [1, 4], [7]], [[0, 2, 3, 6], [5], [1, 4], [7]], [[0], [2, 3], [6], [5], [1], [4, 7]], [[0], [2], [3, 6], [5], [1], [4, 7]], [[0, 2, 3, 6], [5], [1], [4, 7]], [[0], [2], [3], [6], [5], [1, 4, 7]], [[0, 2], [3], [6], [5], [1, 4, 7]], [[0, 2, 3], [6], [5], [1, 4, 7]], [[0], [2, 3, 6], [5], [1, 4, 7]], [[0, 2, 3, 6], [5], [1, 4, 7]]] :=
  of_decide_eq_true checkedBatch300.2.2.2.2

def out305 : List Schedule := []

def out306 : List Schedule := []

def out307 : List Schedule := []

def out308 : List Schedule := []

def out309 : List Schedule := []

private theorem checkedBatch305 :
    (decide (fastSearch 0 11 [2, 0, 3, 6, 5, 1, 4, 7] = out305) = true) ∧
    (decide (fastSearch 0 11 [3, 2, 0, 6, 5, 1, 4, 7] = out306) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 2, 1, 5, 6, 7, 4] = out307) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 3, 2, 1, 6, 7, 4] = out308) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 2, 6, 3, 1, 7, 4] = out309) = true) := by decide +kernel

theorem checked305 : fastSearch 0 11 [2, 0, 3, 6, 5, 1, 4, 7] = out305 :=
  of_decide_eq_true checkedBatch305.1

theorem checked306 : fastSearch 0 11 [3, 2, 0, 6, 5, 1, 4, 7] = out306 :=
  of_decide_eq_true checkedBatch305.2.1

theorem checked307 : fastSearch 0 11 [0, 3, 2, 1, 5, 6, 7, 4] = out307 :=
  of_decide_eq_true checkedBatch305.2.2.1

theorem checked308 : fastSearch 0 10 [0, 5, 3, 2, 1, 6, 7, 4] = out308 :=
  of_decide_eq_true checkedBatch305.2.2.2.1

theorem checked309 : fastSearch 0 9 [0, 5, 2, 6, 3, 1, 7, 4] = out309 :=
  of_decide_eq_true checkedBatch305.2.2.2.2

def out310 : List Schedule := []

def out311 : List Schedule := []

def out312 : List Schedule := []

def out314 : List Schedule := []

private theorem checkedBatch310 :
    (decide (fastSearch 0 9 [0, 5, 2, 3, 6, 7, 1, 4] = out310) = true) ∧
    (decide (fastSearch 0 9 [0, 2, 5, 6, 3, 7, 1, 4] = out311) = true) ∧
    (decide (fastSearch 0 9 [5, 2, 0, 6, 3, 7, 1, 4] = out312) = true) ∧
    (decide (fastNext 0 [0, 2, 5, 3, 6, 1, 7, 4] = [[[0], [2, 5], [3, 6], [1], [7], [4]],
      [[0], [2, 5], [3], [6], [1, 7], [4]],
      [[0], [2], [5], [3, 6], [1, 7], [4]],
      [[0, 2, 5], [3, 6], [1, 7], [4]]]) = true) ∧
    (decide (fastSearch 0 10 [5, 3, 2, 0, 6, 1, 7, 4] = out314) = true) := by decide +kernel

theorem checked310 : fastSearch 0 9 [0, 5, 2, 3, 6, 7, 1, 4] = out310 :=
  of_decide_eq_true checkedBatch310.1

theorem checked311 : fastSearch 0 9 [0, 2, 5, 6, 3, 7, 1, 4] = out311 :=
  of_decide_eq_true checkedBatch310.2.1

theorem checked312 : fastSearch 0 9 [5, 2, 0, 6, 3, 7, 1, 4] = out312 :=
  of_decide_eq_true checkedBatch310.2.2.1

theorem next313 : fastNext 0 [0, 2, 5, 3, 6, 1, 7, 4] = [[[0], [2, 5], [3, 6], [1], [7], [4]], [[0], [2, 5], [3], [6], [1, 7], [4]], [[0], [2], [5], [3, 6], [1, 7], [4]], [[0, 2, 5], [3, 6], [1, 7], [4]]] :=
  of_decide_eq_true checkedBatch310.2.2.2.1

theorem checked314 : fastSearch 0 10 [5, 3, 2, 0, 6, 1, 7, 4] = out314 :=
  of_decide_eq_true checkedBatch310.2.2.2.2

def out315 : List Schedule := []

def out316 : List Schedule := []

def out317 : List Schedule := []

def out318 : List Schedule := []

def out319 : List Schedule := []

private theorem checkedBatch315 :
    (decide (fastSearch 0 10 [0, 3, 2, 5, 1, 7, 6, 4] = out315) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 5, 3, 1, 7, 6, 4] = out316) = true) ∧
    (decide (fastSearch 0 10 [5, 3, 2, 0, 1, 7, 6, 4] = out317) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 3, 5, 7, 6, 1, 4] = out318) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 3, 5, 7, 6, 1, 4] = out319) = true) := by decide +kernel

theorem checked315 : fastSearch 0 10 [0, 3, 2, 5, 1, 7, 6, 4] = out315 :=
  of_decide_eq_true checkedBatch315.1

theorem checked316 : fastSearch 0 10 [0, 2, 5, 3, 1, 7, 6, 4] = out316 :=
  of_decide_eq_true checkedBatch315.2.1

theorem checked317 : fastSearch 0 10 [5, 3, 2, 0, 1, 7, 6, 4] = out317 :=
  of_decide_eq_true checkedBatch315.2.2.1

theorem checked318 : fastSearch 0 10 [0, 2, 3, 5, 7, 6, 1, 4] = out318 :=
  of_decide_eq_true checkedBatch315.2.2.2.1

theorem checked319 : fastSearch 0 10 [2, 0, 3, 5, 7, 6, 1, 4] = out319 :=
  of_decide_eq_true checkedBatch315.2.2.2.2

end MarkedDeterminantCoverage0
