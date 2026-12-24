/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction16
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction16.checked320
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out320 : List Schedule := []

def out321 : List Schedule := []

def out322 : List Schedule := []

def out323 : List Schedule := []

private theorem checkedBatch320 :
    (decide (fastSearch 2 10 [2, 4, 1, 6, 0, 7, 5, 3] = out320) = true) ∧
    (decide (fastSearch 2 10 [4, 2, 1, 6, 0, 7, 5, 3] = out321) = true) ∧
    (decide (fastSearch 2 10 [4, 2, 1, 6, 7, 5, 3, 0] = out322) = true) ∧
    (decide (fastSearch 2 10 [4, 2, 6, 1, 7, 5, 3, 0] = out323) = true) ∧
    (decide (fastNext 2 [2, 4, 1, 6, 0, 3, 5, 7] = [[[2], [4], [1, 6], [0, 3], [5], [7]],
      [[2], [4], [1, 6], [0], [3, 5], [7]],
      [[2], [4], [1], [6], [0, 3, 5], [7]],
      [[2, 4], [1], [6], [0, 3, 5], [7]],
      [[2], [4], [1, 6], [0], [3], [5, 7]],
      [[2], [4], [1], [6], [0, 3], [5, 7]],
      [[2, 4], [1, 6], [0, 3], [5, 7]],
      [[2], [4], [1], [6], [0], [3, 5, 7]],
      [[2, 4], [1], [6], [0], [3, 5, 7]],
      [[2, 4], [1], [6], [0, 3, 5, 7]],
      [[2, 4], [1, 6], [0, 3, 5, 7]]]) = true) := by decide +kernel

theorem checked320 : fastSearch 2 10 [2, 4, 1, 6, 0, 7, 5, 3] = out320 :=
  of_decide_eq_true checkedBatch320.1

theorem checked321 : fastSearch 2 10 [4, 2, 1, 6, 0, 7, 5, 3] = out321 :=
  of_decide_eq_true checkedBatch320.2.1

theorem checked322 : fastSearch 2 10 [4, 2, 1, 6, 7, 5, 3, 0] = out322 :=
  of_decide_eq_true checkedBatch320.2.2.1

theorem checked323 : fastSearch 2 10 [4, 2, 6, 1, 7, 5, 3, 0] = out323 :=
  of_decide_eq_true checkedBatch320.2.2.2.1

theorem next324 : fastNext 2 [2, 4, 1, 6, 0, 3, 5, 7] = [[[2], [4], [1, 6], [0, 3], [5], [7]], [[2], [4], [1, 6], [0], [3, 5], [7]], [[2], [4], [1], [6], [0, 3, 5], [7]], [[2, 4], [1], [6], [0, 3, 5], [7]], [[2], [4], [1, 6], [0], [3], [5, 7]], [[2], [4], [1], [6], [0, 3], [5, 7]], [[2, 4], [1, 6], [0, 3], [5, 7]], [[2], [4], [1], [6], [0], [3, 5, 7]], [[2, 4], [1], [6], [0], [3, 5, 7]], [[2, 4], [1], [6], [0, 3, 5, 7]], [[2, 4], [1, 6], [0, 3, 5, 7]]] :=
  of_decide_eq_true checkedBatch320.2.2.2.2

def out325 : List Schedule := []

def out326 : List Schedule := []

def out327 : List Schedule := []

def out328 : List Schedule := []

def out329 : List Schedule := []

private theorem checkedBatch325 :
    (decide (fastSearch 2 11 [2, 4, 1, 0, 6, 5, 3, 7] = out325) = true) ∧
    (decide (fastSearch 2 10 [2, 6, 4, 1, 0, 5, 3, 7] = out326) = true) ∧
    (decide (fastSearch 2 10 [2, 4, 1, 6, 5, 0, 3, 7] = out327) = true) ∧
    (decide (fastSearch 2 10 [2, 1, 6, 4, 5, 0, 3, 7] = out328) = true) ∧
    (decide (fastSearch 2 10 [2, 4, 1, 6, 0, 5, 7, 3] = out329) = true) := by decide +kernel

theorem checked325 : fastSearch 2 11 [2, 4, 1, 0, 6, 5, 3, 7] = out325 :=
  of_decide_eq_true checkedBatch325.1

theorem checked326 : fastSearch 2 10 [2, 6, 4, 1, 0, 5, 3, 7] = out326 :=
  of_decide_eq_true checkedBatch325.2.1

theorem checked327 : fastSearch 2 10 [2, 4, 1, 6, 5, 0, 3, 7] = out327 :=
  of_decide_eq_true checkedBatch325.2.2.1

theorem checked328 : fastSearch 2 10 [2, 1, 6, 4, 5, 0, 3, 7] = out328 :=
  of_decide_eq_true checkedBatch325.2.2.2.1

theorem checked329 : fastSearch 2 10 [2, 4, 1, 6, 0, 5, 7, 3] = out329 :=
  of_decide_eq_true checkedBatch325.2.2.2.2

def out330 : List Schedule := []

def out331 : List Schedule := []

def out332 : List Schedule := []

def out334 : List Schedule := []

private theorem checkedBatch330 :
    (decide (fastSearch 2 10 [2, 1, 6, 4, 0, 5, 7, 3] = out330) = true) ∧
    (decide (fastSearch 2 10 [2, 1, 4, 6, 5, 0, 7, 3] = out331) = true) ∧
    (decide (fastSearch 2 10 [2, 6, 4, 1, 5, 0, 7, 3] = out332) = true) ∧
    (decide (fastNext 2 [2, 1, 4, 6, 0, 5, 3, 7] = [[[2], [1, 4, 6], [0], [5], [3], [7]],
      [[2], [1, 4], [6], [0, 5], [3], [7]],
      [[2], [1], [4, 6], [0, 5], [3], [7]],
      [[2], [1, 4], [6], [0], [5], [3, 7]],
      [[2], [1], [4, 6], [0], [5], [3, 7]],
      [[2], [1], [4], [6], [0, 5], [3, 7]],
      [[2], [1, 4, 6], [0, 5], [3, 7]]]) = true) ∧
    (decide (fastSearch 2 11 [2, 4, 1, 0, 6, 3, 7, 5] = out334) = true) := by decide +kernel

theorem checked330 : fastSearch 2 10 [2, 1, 6, 4, 0, 5, 7, 3] = out330 :=
  of_decide_eq_true checkedBatch330.1

theorem checked331 : fastSearch 2 10 [2, 1, 4, 6, 5, 0, 7, 3] = out331 :=
  of_decide_eq_true checkedBatch330.2.1

theorem checked332 : fastSearch 2 10 [2, 6, 4, 1, 5, 0, 7, 3] = out332 :=
  of_decide_eq_true checkedBatch330.2.2.1

theorem next333 : fastNext 2 [2, 1, 4, 6, 0, 5, 3, 7] = [[[2], [1, 4, 6], [0], [5], [3], [7]], [[2], [1, 4], [6], [0, 5], [3], [7]], [[2], [1], [4, 6], [0, 5], [3], [7]], [[2], [1, 4], [6], [0], [5], [3, 7]], [[2], [1], [4, 6], [0], [5], [3, 7]], [[2], [1], [4], [6], [0, 5], [3, 7]], [[2], [1, 4, 6], [0, 5], [3, 7]]] :=
  of_decide_eq_true checkedBatch330.2.2.2.1

theorem checked334 : fastSearch 2 11 [2, 4, 1, 0, 6, 3, 7, 5] = out334 :=
  of_decide_eq_true checkedBatch330.2.2.2.2

def out335 : List Schedule := []

def out336 : List Schedule := []

def out337 : List Schedule := []

def out338 : List Schedule := []

def out339 : List Schedule := []

private theorem checkedBatch335 :
    (decide (fastSearch 2 10 [2, 6, 4, 1, 0, 3, 7, 5] = out335) = true) ∧
    (decide (fastSearch 2 10 [2, 1, 6, 4, 3, 0, 7, 5] = out336) = true) ∧
    (decide (fastSearch 2 10 [2, 1, 6, 4, 0, 7, 3, 5] = out337) = true) ∧
    (decide (fastSearch 2 10 [2, 1, 4, 6, 7, 3, 0, 5] = out338) = true) ∧
    (decide (fastSearch 2 10 [2, 6, 4, 1, 7, 3, 0, 5] = out339) = true) := by decide +kernel

theorem checked335 : fastSearch 2 10 [2, 6, 4, 1, 0, 3, 7, 5] = out335 :=
  of_decide_eq_true checkedBatch335.1

theorem checked336 : fastSearch 2 10 [2, 1, 6, 4, 3, 0, 7, 5] = out336 :=
  of_decide_eq_true checkedBatch335.2.1

theorem checked337 : fastSearch 2 10 [2, 1, 6, 4, 0, 7, 3, 5] = out337 :=
  of_decide_eq_true checkedBatch335.2.2.1

theorem checked338 : fastSearch 2 10 [2, 1, 4, 6, 7, 3, 0, 5] = out338 :=
  of_decide_eq_true checkedBatch335.2.2.2.1

theorem checked339 : fastSearch 2 10 [2, 6, 4, 1, 7, 3, 0, 5] = out339 :=
  of_decide_eq_true checkedBatch335.2.2.2.2

end MarkedDeterminantCoverage2
