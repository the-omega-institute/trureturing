/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction14
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction14.checked280
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out280 : List Schedule := []

def out281 : List Schedule := []

def out282 : List Schedule := []

def out283 : List Schedule := []

def out284 : List Schedule := []

private theorem checkedBatch280 :
    (decide (fastSearch 1 10 [6, 4, 1, 0, 2, 7, 3, 5] = out280) = true) ∧
    (decide (fastSearch 1 10 [0, 1, 4, 6, 7, 3, 2, 5] = out281) = true) ∧
    (decide (fastSearch 1 10 [1, 0, 4, 6, 7, 3, 2, 5] = out282) = true) ∧
    (decide (fastSearch 1 10 [0, 4, 1, 6, 7, 3, 2, 5] = out283) = true) ∧
    (decide (fastSearch 1 10 [4, 1, 0, 6, 7, 3, 2, 5] = out284) = true) := by decide +kernel

theorem checked280 : fastSearch 1 10 [6, 4, 1, 0, 2, 7, 3, 5] = out280 :=
  of_decide_eq_true checkedBatch280.1

theorem checked281 : fastSearch 1 10 [0, 1, 4, 6, 7, 3, 2, 5] = out281 :=
  of_decide_eq_true checkedBatch280.2.1

theorem checked282 : fastSearch 1 10 [1, 0, 4, 6, 7, 3, 2, 5] = out282 :=
  of_decide_eq_true checkedBatch280.2.2.1

theorem checked283 : fastSearch 1 10 [0, 4, 1, 6, 7, 3, 2, 5] = out283 :=
  of_decide_eq_true checkedBatch280.2.2.2.1

theorem checked284 : fastSearch 1 10 [4, 1, 0, 6, 7, 3, 2, 5] = out284 :=
  of_decide_eq_true checkedBatch280.2.2.2.2

def out285 : List Schedule := []

def out286 : List Schedule := []

def out288 : List Schedule := []

def out289 : List Schedule := []

private theorem checkedBatch285 :
    (decide (fastSearch 1 10 [0, 6, 4, 1, 7, 3, 2, 5] = out285) = true) ∧
    (decide (fastSearch 1 10 [6, 4, 1, 0, 7, 3, 2, 5] = out286) = true) ∧
    (decide (fastNext 1 [0, 1, 4, 6, 2, 3, 7, 5] = [[[0, 1, 4], [6], [2], [3], [7], [5]],
      [[0], [1], [4, 6], [2, 3], [7], [5]],
      [[0, 1, 4, 6], [2, 3], [7], [5]],
      [[0], [1], [4, 6], [2], [3, 7], [5]],
      [[0, 1, 4, 6], [2], [3, 7], [5]],
      [[0], [1], [4], [6], [2, 3, 7], [5]],
      [[0, 1], [4], [6], [2, 3, 7], [5]],
      [[0], [1, 4], [6], [2, 3, 7], [5]],
      [[0, 1, 4], [6], [2, 3, 7], [5]],
      [[0], [1, 4, 6], [2, 3, 7], [5]],
      [[0, 1, 4, 6], [2, 3, 7], [5]]]) = true) ∧
    (decide (fastSearch 1 11 [4, 1, 0, 6, 2, 3, 7, 5] = out288) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 4, 2, 6, 7, 5, 3] = out289) = true) := by decide +kernel

theorem checked285 : fastSearch 1 10 [0, 6, 4, 1, 7, 3, 2, 5] = out285 :=
  of_decide_eq_true checkedBatch285.1

theorem checked286 : fastSearch 1 10 [6, 4, 1, 0, 7, 3, 2, 5] = out286 :=
  of_decide_eq_true checkedBatch285.2.1

theorem next287 : fastNext 1 [0, 1, 4, 6, 2, 3, 7, 5] = [[[0, 1, 4], [6], [2], [3], [7], [5]], [[0], [1], [4, 6], [2, 3], [7], [5]], [[0, 1, 4, 6], [2, 3], [7], [5]], [[0], [1], [4, 6], [2], [3, 7], [5]], [[0, 1, 4, 6], [2], [3, 7], [5]], [[0], [1], [4], [6], [2, 3, 7], [5]], [[0, 1], [4], [6], [2, 3, 7], [5]], [[0], [1, 4], [6], [2, 3, 7], [5]], [[0, 1, 4], [6], [2, 3, 7], [5]], [[0], [1, 4, 6], [2, 3, 7], [5]], [[0, 1, 4, 6], [2, 3, 7], [5]]] :=
  of_decide_eq_true checkedBatch285.2.2.1

theorem checked288 : fastSearch 1 11 [4, 1, 0, 6, 2, 3, 7, 5] = out288 :=
  of_decide_eq_true checkedBatch285.2.2.2.1

theorem checked289 : fastSearch 1 11 [0, 1, 4, 2, 6, 7, 5, 3] = out289 :=
  of_decide_eq_true checkedBatch285.2.2.2.2

def out290 : List Schedule := []

def out291 : List Schedule := []

def out292 : List Schedule := []

def out293 : List Schedule := []

private theorem checkedBatch290 :
    (decide (fastSearch 1 11 [1, 0, 4, 2, 6, 7, 5, 3] = out290) = true) ∧
    (decide (fastSearch 1 11 [0, 4, 1, 2, 6, 7, 5, 3] = out291) = true) ∧
    (decide (fastSearch 1 11 [4, 1, 0, 2, 6, 7, 5, 3] = out292) = true) ∧
    (decide (fastSearch 1 11 [4, 1, 0, 6, 2, 7, 5, 3] = out293) = true) ∧
    (decide (fastNext 1 [0, 1, 4, 2, 6, 3, 5, 7] = [[[0, 1, 4], [2], [6], [3], [5], [7]],
      [[0], [1], [4], [2, 6], [3, 5], [7]],
      [[0, 1, 4], [2, 6], [3, 5], [7]],
      [[0], [1], [4], [2, 6], [3], [5, 7]],
      [[0, 1, 4], [2, 6], [3], [5, 7]],
      [[0], [1], [4], [2], [6], [3, 5, 7]],
      [[0, 1], [4], [2], [6], [3, 5, 7]],
      [[0], [1, 4], [2], [6], [3, 5, 7]],
      [[0, 1, 4], [2], [6], [3, 5, 7]],
      [[0, 1, 4], [2, 6], [3, 5, 7]]]) = true) := by decide +kernel

theorem checked290 : fastSearch 1 11 [1, 0, 4, 2, 6, 7, 5, 3] = out290 :=
  of_decide_eq_true checkedBatch290.1

theorem checked291 : fastSearch 1 11 [0, 4, 1, 2, 6, 7, 5, 3] = out291 :=
  of_decide_eq_true checkedBatch290.2.1

theorem checked292 : fastSearch 1 11 [4, 1, 0, 2, 6, 7, 5, 3] = out292 :=
  of_decide_eq_true checkedBatch290.2.2.1

theorem checked293 : fastSearch 1 11 [4, 1, 0, 6, 2, 7, 5, 3] = out293 :=
  of_decide_eq_true checkedBatch290.2.2.2.1

theorem next294 : fastNext 1 [0, 1, 4, 2, 6, 3, 5, 7] = [[[0, 1, 4], [2], [6], [3], [5], [7]], [[0], [1], [4], [2, 6], [3, 5], [7]], [[0, 1, 4], [2, 6], [3, 5], [7]], [[0], [1], [4], [2, 6], [3], [5, 7]], [[0, 1, 4], [2, 6], [3], [5, 7]], [[0], [1], [4], [2], [6], [3, 5, 7]], [[0, 1], [4], [2], [6], [3, 5, 7]], [[0], [1, 4], [2], [6], [3, 5, 7]], [[0, 1, 4], [2], [6], [3, 5, 7]], [[0, 1, 4], [2, 6], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch290.2.2.2.2

def out295 : List Schedule := []

def out296 : List Schedule := []

def out297 : List Schedule := []

def out298 : List Schedule := []

def out299 : List Schedule := []

private theorem checkedBatch295 :
    (decide (fastSearch 1 12 [4, 2, 1, 0, 6, 3, 5, 7] = out295) = true) ∧
    (decide (fastSearch 1 11 [4, 1, 0, 2, 3, 6, 7, 5] = out296) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 4, 6, 3, 2, 7, 5] = out297) = true) ∧
    (decide (fastSearch 1 11 [1, 0, 4, 6, 3, 2, 7, 5] = out298) = true) ∧
    (decide (fastSearch 1 11 [0, 4, 1, 6, 3, 2, 7, 5] = out299) = true) := by decide +kernel

theorem checked295 : fastSearch 1 12 [4, 2, 1, 0, 6, 3, 5, 7] = out295 :=
  of_decide_eq_true checkedBatch295.1

theorem checked296 : fastSearch 1 11 [4, 1, 0, 2, 3, 6, 7, 5] = out296 :=
  of_decide_eq_true checkedBatch295.2.1

theorem checked297 : fastSearch 1 11 [0, 1, 4, 6, 3, 2, 7, 5] = out297 :=
  of_decide_eq_true checkedBatch295.2.2.1

theorem checked298 : fastSearch 1 11 [1, 0, 4, 6, 3, 2, 7, 5] = out298 :=
  of_decide_eq_true checkedBatch295.2.2.2.1

theorem checked299 : fastSearch 1 11 [0, 4, 1, 6, 3, 2, 7, 5] = out299 :=
  of_decide_eq_true checkedBatch295.2.2.2.2

end MarkedDeterminantCoverage1
