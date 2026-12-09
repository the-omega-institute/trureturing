/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction14
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction14.checked280
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out280 : List Schedule := []

def out281 : List Schedule := []

def out282 : List Schedule := []

def out283 : List Schedule := []

private theorem checkedBatch280 :
    (decide (fastSearch 0 11 [2, 0, 5, 3, 1, 7, 6, 4] = out280) = true) ∧
    (decide (fastSearch 0 11 [5, 2, 0, 3, 1, 7, 6, 4] = out281) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 5, 3, 7, 6, 4, 1] = out282) = true) ∧
    (decide (fastSearch 0 11 [5, 2, 0, 3, 7, 6, 4, 1] = out283) = true) ∧
    (decide (fastNext 0 [0, 2, 5, 3, 1, 4, 6, 7] = [[[0], [2, 5], [3], [1, 4], [6], [7]],
      [[0], [2, 5], [3], [1], [4, 6], [7]],
      [[0], [2], [5], [3], [1, 4, 6], [7]],
      [[0, 2], [5], [3], [1, 4, 6], [7]],
      [[0, 2, 5], [3], [1, 4, 6], [7]],
      [[0], [2, 5], [3], [1], [4], [6, 7]],
      [[0], [2], [5], [3], [1, 4], [6, 7]],
      [[0, 2, 5], [3], [1, 4], [6, 7]],
      [[0], [2], [5], [3], [1], [4, 6, 7]],
      [[0, 2], [5], [3], [1], [4, 6, 7]],
      [[0, 2, 5], [3], [1], [4, 6, 7]],
      [[0, 2], [5], [3], [1, 4, 6, 7]],
      [[0, 2, 5], [3], [1, 4, 6, 7]]]) = true) := by decide +kernel

theorem checked280 : fastSearch 0 11 [2, 0, 5, 3, 1, 7, 6, 4] = out280 :=
  of_decide_eq_true checkedBatch280.1

theorem checked281 : fastSearch 0 11 [5, 2, 0, 3, 1, 7, 6, 4] = out281 :=
  of_decide_eq_true checkedBatch280.2.1

theorem checked282 : fastSearch 0 11 [2, 0, 5, 3, 7, 6, 4, 1] = out282 :=
  of_decide_eq_true checkedBatch280.2.2.1

theorem checked283 : fastSearch 0 11 [5, 2, 0, 3, 7, 6, 4, 1] = out283 :=
  of_decide_eq_true checkedBatch280.2.2.2.1

theorem next284 : fastNext 0 [0, 2, 5, 3, 1, 4, 6, 7] = [[[0], [2, 5], [3], [1, 4], [6], [7]], [[0], [2, 5], [3], [1], [4, 6], [7]], [[0], [2], [5], [3], [1, 4, 6], [7]], [[0, 2], [5], [3], [1, 4, 6], [7]], [[0, 2, 5], [3], [1, 4, 6], [7]], [[0], [2, 5], [3], [1], [4], [6, 7]], [[0], [2], [5], [3], [1, 4], [6, 7]], [[0, 2, 5], [3], [1, 4], [6, 7]], [[0], [2], [5], [3], [1], [4, 6, 7]], [[0, 2], [5], [3], [1], [4, 6, 7]], [[0, 2, 5], [3], [1], [4, 6, 7]], [[0, 2], [5], [3], [1, 4, 6, 7]], [[0, 2, 5], [3], [1, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch280.2.2.2.2

def out285 : List Schedule := []

def out286 : List Schedule := []

def out287 : List Schedule := []

def out288 : List Schedule := []

def out289 : List Schedule := []

private theorem checkedBatch285 :
    (decide (fastSearch 0 12 [2, 0, 5, 3, 1, 4, 6, 7] = out285) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 5, 2, 6, 1, 4, 7] = out286) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 5, 2, 1, 6, 7, 4] = out287) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 5, 6, 1, 7, 4] = out288) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 5, 2, 6, 1, 7, 4] = out289) = true) := by decide +kernel

theorem checked285 : fastSearch 0 12 [2, 0, 5, 3, 1, 4, 6, 7] = out285 :=
  of_decide_eq_true checkedBatch285.1

theorem checked286 : fastSearch 0 10 [0, 3, 5, 2, 6, 1, 4, 7] = out286 :=
  of_decide_eq_true checkedBatch285.2.1

theorem checked287 : fastSearch 0 10 [0, 3, 5, 2, 1, 6, 7, 4] = out287 :=
  of_decide_eq_true checkedBatch285.2.2.1

theorem checked288 : fastSearch 0 10 [0, 3, 2, 5, 6, 1, 7, 4] = out288 :=
  of_decide_eq_true checkedBatch285.2.2.2.1

theorem checked289 : fastSearch 0 10 [3, 0, 5, 2, 6, 1, 7, 4] = out289 :=
  of_decide_eq_true checkedBatch285.2.2.2.2

def out291 : List Schedule := []

def out292 : List Schedule := []

def out293 : List Schedule := []

def out294 : List Schedule := []

private theorem checkedBatch290 :
    (decide (fastNext 0 [0, 3, 2, 5, 1, 6, 4, 7] = [[[0], [3], [2, 5], [1, 6], [4], [7]],
      [[0], [3], [2, 5], [1], [6], [4, 7]],
      [[0], [3], [2], [5], [1, 6], [4, 7]],
      [[0, 3], [2, 5], [1, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 2, 1, 6, 5, 4, 7] = out291) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 3, 2, 5, 1, 4, 7] = out292) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 6, 5, 4, 1, 7] = out293) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 6, 3, 5, 4, 1, 7] = out294) = true) := by decide +kernel

theorem next290 : fastNext 0 [0, 3, 2, 5, 1, 6, 4, 7] = [[[0], [3], [2, 5], [1, 6], [4], [7]], [[0], [3], [2, 5], [1], [6], [4, 7]], [[0], [3], [2], [5], [1, 6], [4, 7]], [[0, 3], [2, 5], [1, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch290.1

theorem checked291 : fastSearch 0 11 [0, 3, 2, 1, 6, 5, 4, 7] = out291 :=
  of_decide_eq_true checkedBatch290.2.1

theorem checked292 : fastSearch 0 10 [0, 6, 3, 2, 5, 1, 4, 7] = out292 :=
  of_decide_eq_true checkedBatch290.2.2.1

theorem checked293 : fastSearch 0 10 [0, 3, 2, 6, 5, 4, 1, 7] = out293 :=
  of_decide_eq_true checkedBatch290.2.2.2.1

theorem checked294 : fastSearch 0 10 [0, 2, 6, 3, 5, 4, 1, 7] = out294 :=
  of_decide_eq_true checkedBatch290.2.2.2.2

def out295 : List Schedule := []

def out296 : List Schedule := []

def out297 : List Schedule := []

def out298 : List Schedule := []

def out299 : List Schedule := []

private theorem checkedBatch295 :
    (decide (fastSearch 0 10 [6, 3, 2, 0, 5, 4, 1, 7] = out295) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 6, 5, 1, 7, 4] = out296) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 6, 3, 5, 1, 7, 4] = out297) = true) ∧
    (decide (fastSearch 0 10 [6, 3, 2, 0, 5, 1, 7, 4] = out298) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 3, 6, 5, 7, 4, 1] = out299) = true) := by decide +kernel

theorem checked295 : fastSearch 0 10 [6, 3, 2, 0, 5, 4, 1, 7] = out295 :=
  of_decide_eq_true checkedBatch295.1

theorem checked296 : fastSearch 0 10 [0, 3, 2, 6, 5, 1, 7, 4] = out296 :=
  of_decide_eq_true checkedBatch295.2.1

theorem checked297 : fastSearch 0 10 [0, 2, 6, 3, 5, 1, 7, 4] = out297 :=
  of_decide_eq_true checkedBatch295.2.2.1

theorem checked298 : fastSearch 0 10 [6, 3, 2, 0, 5, 1, 7, 4] = out298 :=
  of_decide_eq_true checkedBatch295.2.2.2.1

theorem checked299 : fastSearch 0 10 [0, 2, 3, 6, 5, 7, 4, 1] = out299 :=
  of_decide_eq_true checkedBatch295.2.2.2.2

end MarkedDeterminantCoverage0
