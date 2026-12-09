/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction16
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction16.checked320
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out320 : List Schedule := []

def out321 : List Schedule := []

def out322 : List Schedule := []

def out324 : List Schedule := []

private theorem checkedBatch320 :
    (decide (fastSearch 5 11 [2, 4, 1, 3, 6, 0, 7, 5] = out320) = true) ∧
    (decide (fastSearch 5 11 [2, 4, 1, 3, 0, 7, 6, 5] = out321) = true) ∧
    (decide (fastSearch 5 11 [2, 1, 4, 3, 7, 6, 0, 5] = out322) = true) ∧
    (decide (fastNext 5 [2, 1, 4, 3, 0, 6, 7, 5] = [[[2], [1, 4], [3], [0, 6], [7], [5]],
      [[2], [1, 4], [3], [0], [6, 7], [5]],
      [[2], [1], [4], [3], [0, 6, 7], [5]]]) = true) ∧
    (decide (fastSearch 5 12 [2, 1, 0, 6, 4, 3, 7, 5] = out324) = true) := by decide +kernel

theorem checked320 : fastSearch 5 11 [2, 4, 1, 3, 6, 0, 7, 5] = out320 :=
  of_decide_eq_true checkedBatch320.1

theorem checked321 : fastSearch 5 11 [2, 4, 1, 3, 0, 7, 6, 5] = out321 :=
  of_decide_eq_true checkedBatch320.2.1

theorem checked322 : fastSearch 5 11 [2, 1, 4, 3, 7, 6, 0, 5] = out322 :=
  of_decide_eq_true checkedBatch320.2.2.1

theorem next323 : fastNext 5 [2, 1, 4, 3, 0, 6, 7, 5] = [[[2], [1, 4], [3], [0, 6], [7], [5]], [[2], [1, 4], [3], [0], [6, 7], [5]], [[2], [1], [4], [3], [0, 6, 7], [5]]] :=
  of_decide_eq_true checkedBatch320.2.2.2.1

theorem checked324 : fastSearch 5 12 [2, 1, 0, 6, 4, 3, 7, 5] = out324 :=
  of_decide_eq_true checkedBatch320.2.2.2.2

def out325 : List Schedule := []

def out327 : List Schedule := []

def out328 : List Schedule := []

def out329 : List Schedule := []

private theorem checkedBatch325 :
    (decide (fastSearch 5 12 [2, 1, 6, 4, 3, 0, 7, 5] = out325) = true) ∧
    (decide (fastNext 5 [2, 1, 0, 3, 4, 6, 5, 7] = [[[2], [1], [0, 3, 4], [6], [5], [7]],
      [[2], [1], [0, 3], [4, 6], [5], [7]],
      [[2], [1], [0], [3, 4, 6], [5], [7]],
      [[2], [1], [0, 3, 4], [6], [5, 7]],
      [[2], [1], [0], [3, 4, 6], [5, 7]],
      [[2], [1], [0, 3, 4, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 5 11 [3, 2, 0, 4, 6, 1, 5, 7] = out327) = true) ∧
    (decide (fastSearch 5 11 [3, 0, 4, 2, 6, 1, 5, 7] = out328) = true) ∧
    (decide (fastSearch 5 11 [3, 4, 2, 0, 1, 6, 7, 5] = out329) = true) := by decide +kernel

theorem checked325 : fastSearch 5 12 [2, 1, 6, 4, 3, 0, 7, 5] = out325 :=
  of_decide_eq_true checkedBatch325.1

theorem next326 : fastNext 5 [2, 1, 0, 3, 4, 6, 5, 7] = [[[2], [1], [0, 3, 4], [6], [5], [7]], [[2], [1], [0, 3], [4, 6], [5], [7]], [[2], [1], [0], [3, 4, 6], [5], [7]], [[2], [1], [0, 3, 4], [6], [5, 7]], [[2], [1], [0], [3, 4, 6], [5, 7]], [[2], [1], [0, 3, 4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch325.2.1

theorem checked327 : fastSearch 5 11 [3, 2, 0, 4, 6, 1, 5, 7] = out327 :=
  of_decide_eq_true checkedBatch325.2.2.1

theorem checked328 : fastSearch 5 11 [3, 0, 4, 2, 6, 1, 5, 7] = out328 :=
  of_decide_eq_true checkedBatch325.2.2.2.1

theorem checked329 : fastSearch 5 11 [3, 4, 2, 0, 1, 6, 7, 5] = out329 :=
  of_decide_eq_true checkedBatch325.2.2.2.2

def out331 : List Schedule := []

def out332 : List Schedule := []

def out333 : List Schedule := []

def out334 : List Schedule := []

private theorem checkedBatch330 :
    (decide (fastNext 5 [3, 0, 2, 4, 1, 6, 5, 7] = [[[3], [0, 2, 4], [1], [6], [5], [7]],
      [[3], [0, 2], [4], [1, 6], [5], [7]],
      [[3], [0], [2, 4], [1, 6], [5], [7]],
      [[3], [0, 2, 4], [1], [6], [5, 7]]]) = true) ∧
    (decide (fastSearch 5 12 [3, 0, 2, 1, 6, 4, 5, 7] = out331) = true) ∧
    (decide (fastSearch 5 12 [0, 3, 2, 6, 4, 1, 5, 7] = out332) = true) ∧
    (decide (fastSearch 5 11 [3, 0, 6, 2, 4, 1, 7, 5] = out333) = true) ∧
    (decide (fastSearch 5 11 [3, 0, 2, 6, 4, 7, 1, 5] = out334) = true) := by decide +kernel

theorem next330 : fastNext 5 [3, 0, 2, 4, 1, 6, 5, 7] = [[[3], [0, 2, 4], [1], [6], [5], [7]], [[3], [0, 2], [4], [1, 6], [5], [7]], [[3], [0], [2, 4], [1, 6], [5], [7]], [[3], [0, 2, 4], [1], [6], [5, 7]]] :=
  of_decide_eq_true checkedBatch330.1

theorem checked331 : fastSearch 5 12 [3, 0, 2, 1, 6, 4, 5, 7] = out331 :=
  of_decide_eq_true checkedBatch330.2.1

theorem checked332 : fastSearch 5 12 [0, 3, 2, 6, 4, 1, 5, 7] = out332 :=
  of_decide_eq_true checkedBatch330.2.2.1

theorem checked333 : fastSearch 5 11 [3, 0, 6, 2, 4, 1, 7, 5] = out333 :=
  of_decide_eq_true checkedBatch330.2.2.2.1

theorem checked334 : fastSearch 5 11 [3, 0, 2, 6, 4, 7, 1, 5] = out334 :=
  of_decide_eq_true checkedBatch330.2.2.2.2

def out335 : List Schedule := []

def out338 : List Schedule := []

def out339 : List Schedule := []

private theorem checkedBatch335 :
    (decide (fastSearch 5 11 [0, 3, 6, 2, 4, 7, 1, 5] = out335) = true) ∧
    (decide (fastNext 5 [0, 3, 2, 6, 4, 1, 7, 5] = [[[0, 3], [2, 6], [4], [1], [7], [5]],
      [[0, 3], [2], [6], [4], [1, 7], [5]],
      [[0], [3], [2, 6], [4], [1, 7], [5]]]) = true) ∧
    (decide (fastNext 5 [0, 3, 2, 1, 4, 6, 5, 7] = [[[0, 3], [2], [1, 4], [6], [5], [7]],
      [[0, 3], [2], [1], [4, 6], [5], [7]],
      [[0], [3], [2], [1, 4, 6], [5], [7]],
      [[0], [3], [2], [1, 4, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 5 13 [3, 2, 1, 0, 4, 6, 5, 7] = out338) = true) ∧
    (decide (fastSearch 5 12 [1, 0, 4, 3, 6, 2, 5, 7] = out339) = true) := by decide +kernel

theorem checked335 : fastSearch 5 11 [0, 3, 6, 2, 4, 7, 1, 5] = out335 :=
  of_decide_eq_true checkedBatch335.1

theorem next336 : fastNext 5 [0, 3, 2, 6, 4, 1, 7, 5] = [[[0, 3], [2, 6], [4], [1], [7], [5]], [[0, 3], [2], [6], [4], [1, 7], [5]], [[0], [3], [2, 6], [4], [1, 7], [5]]] :=
  of_decide_eq_true checkedBatch335.2.1

theorem next337 : fastNext 5 [0, 3, 2, 1, 4, 6, 5, 7] = [[[0, 3], [2], [1, 4], [6], [5], [7]], [[0, 3], [2], [1], [4, 6], [5], [7]], [[0], [3], [2], [1, 4, 6], [5], [7]], [[0], [3], [2], [1, 4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch335.2.2.1

theorem checked338 : fastSearch 5 13 [3, 2, 1, 0, 4, 6, 5, 7] = out338 :=
  of_decide_eq_true checkedBatch335.2.2.2.1

theorem checked339 : fastSearch 5 12 [1, 0, 4, 3, 6, 2, 5, 7] = out339 :=
  of_decide_eq_true checkedBatch335.2.2.2.2

end MarkedDeterminantCoverage5
