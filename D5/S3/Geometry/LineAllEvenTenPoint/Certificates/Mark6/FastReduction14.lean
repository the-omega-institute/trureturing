/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction14
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction14.checked280
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out280 : List Schedule := []

def out281 : List Schedule := []

def out282 : List Schedule := []

def out283 : List Schedule := []

private theorem checkedBatch280 :
    (decide (fastSearch 6 9 [4, 2, 5, 0, 7, 6, 3, 1] = out280) = true) ∧
    (decide (fastSearch 6 9 [4, 2, 0, 7, 5, 6, 3, 1] = out281) = true) ∧
    (decide (fastSearch 6 9 [2, 4, 7, 5, 0, 6, 3, 1] = out282) = true) ∧
    (decide (fastSearch 6 9 [4, 2, 7, 5, 0, 6, 3, 1] = out283) = true) ∧
    (decide (fastNext 6 [2, 4, 0, 5, 7, 1, 3, 6] = [[[2, 4], [0, 5], [7], [1], [3], [6]],
      [[2, 4], [0], [5, 7], [1], [3], [6]],
      [[2], [4], [0, 5, 7], [1], [3], [6]],
      [[2, 4], [0], [5], [7], [1, 3], [6]],
      [[2], [4], [0, 5], [7], [1, 3], [6]],
      [[2], [4], [0], [5, 7], [1, 3], [6]],
      [[2, 4], [0, 5, 7], [1, 3], [6]],
      [[2], [4], [0, 5, 7], [1], [3, 6]],
      [[2, 4], [0, 5], [7], [1, 3, 6]],
      [[2, 4], [0], [5, 7], [1, 3, 6]],
      [[2], [4], [0, 5, 7], [1, 3, 6]],
      [[2, 4], [0, 5, 7], [1, 3, 6]]]) = true) := by decide +kernel

theorem checked280 : fastSearch 6 9 [4, 2, 5, 0, 7, 6, 3, 1] = out280 :=
  of_decide_eq_true checkedBatch280.1

theorem checked281 : fastSearch 6 9 [4, 2, 0, 7, 5, 6, 3, 1] = out281 :=
  of_decide_eq_true checkedBatch280.2.1

theorem checked282 : fastSearch 6 9 [2, 4, 7, 5, 0, 6, 3, 1] = out282 :=
  of_decide_eq_true checkedBatch280.2.2.1

theorem checked283 : fastSearch 6 9 [4, 2, 7, 5, 0, 6, 3, 1] = out283 :=
  of_decide_eq_true checkedBatch280.2.2.2.1

theorem next284 : fastNext 6 [2, 4, 0, 5, 7, 1, 3, 6] = [[[2, 4], [0, 5], [7], [1], [3], [6]], [[2, 4], [0], [5, 7], [1], [3], [6]], [[2], [4], [0, 5, 7], [1], [3], [6]], [[2, 4], [0], [5], [7], [1, 3], [6]], [[2], [4], [0, 5], [7], [1, 3], [6]], [[2], [4], [0], [5, 7], [1, 3], [6]], [[2, 4], [0, 5, 7], [1, 3], [6]], [[2], [4], [0, 5, 7], [1], [3, 6]], [[2, 4], [0, 5], [7], [1, 3, 6]], [[2, 4], [0], [5, 7], [1, 3, 6]], [[2], [4], [0, 5, 7], [1, 3, 6]], [[2, 4], [0, 5, 7], [1, 3, 6]]] :=
  of_decide_eq_true checkedBatch280.2.2.2.2

def out285 : List Schedule := []

def out288 : List Schedule := []

def out289 : List Schedule := []

private theorem checkedBatch285 :
    (decide (fastSearch 6 10 [2, 0, 5, 4, 7, 1, 3, 6] = out285) = true) ∧
    (decide (fastNext 6 [2, 0, 4, 5, 1, 7, 3, 6] = [[[2], [0, 4, 5], [1], [7], [3], [6]],
      [[2], [0, 4], [5], [1, 7], [3], [6]],
      [[2], [0], [4, 5], [1, 7], [3], [6]],
      [[2], [0, 4, 5], [1], [7], [3, 6]]]) = true) ∧
    (decide (fastNext 6 [2, 0, 4, 1, 5, 3, 7, 6] = [[[2], [0, 4], [1, 5], [3], [7], [6]],
      [[2], [0, 4], [1], [5], [3, 7], [6]],
      [[2], [0], [4], [1, 5], [3, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 12 [0, 2, 1, 4, 3, 7, 6, 5] = out288) = true) ∧
    (decide (fastSearch 6 12 [2, 0, 4, 1, 3, 7, 6, 5] = out289) = true) := by decide +kernel

theorem checked285 : fastSearch 6 10 [2, 0, 5, 4, 7, 1, 3, 6] = out285 :=
  of_decide_eq_true checkedBatch285.1

theorem next286 : fastNext 6 [2, 0, 4, 5, 1, 7, 3, 6] = [[[2], [0, 4, 5], [1], [7], [3], [6]], [[2], [0, 4], [5], [1, 7], [3], [6]], [[2], [0], [4, 5], [1, 7], [3], [6]], [[2], [0, 4, 5], [1], [7], [3, 6]]] :=
  of_decide_eq_true checkedBatch285.2.1

theorem next287 : fastNext 6 [2, 0, 4, 1, 5, 3, 7, 6] = [[[2], [0, 4], [1, 5], [3], [7], [6]], [[2], [0, 4], [1], [5], [3, 7], [6]], [[2], [0], [4], [1, 5], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch285.2.2.1

theorem checked288 : fastSearch 6 12 [0, 2, 1, 4, 3, 7, 6, 5] = out288 :=
  of_decide_eq_true checkedBatch285.2.2.2.1

theorem checked289 : fastSearch 6 12 [2, 0, 4, 1, 3, 7, 6, 5] = out289 :=
  of_decide_eq_true checkedBatch285.2.2.2.2

def out290 : List Schedule := []

def out291 : List Schedule := []

def out292 : List Schedule := []

def out294 : List Schedule := []

private theorem checkedBatch290 :
    (decide (fastSearch 6 12 [2, 0, 1, 4, 7, 6, 5, 3] = out290) = true) ∧
    (decide (fastSearch 6 12 [0, 2, 4, 1, 7, 6, 5, 3] = out291) = true) ∧
    (decide (fastSearch 6 12 [2, 0, 4, 1, 7, 6, 5, 3] = out292) = true) ∧
    (decide (fastNext 6 [0, 2, 1, 4, 3, 5, 6, 7] = [[[0, 2], [1, 4], [3], [5], [6], [7]],
      [[0, 2], [1], [4], [3, 5], [6], [7]],
      [[0], [2], [1, 4], [3, 5], [6], [7]],
      [[0, 2], [1, 4], [3, 5, 6], [7]],
      [[0, 2], [1, 4], [3, 5], [6, 7]],
      [[0], [2], [1], [4], [3], [5, 6, 7]],
      [[0, 2], [1, 4], [3], [5, 6, 7]],
      [[0, 2], [1], [4], [3, 5, 6, 7]],
      [[0], [2], [1, 4], [3, 5, 6, 7]],
      [[0, 2], [1, 4], [3, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 12 [4, 1, 0, 3, 2, 5, 6, 7] = out294) = true) := by decide +kernel

theorem checked290 : fastSearch 6 12 [2, 0, 1, 4, 7, 6, 5, 3] = out290 :=
  of_decide_eq_true checkedBatch290.1

theorem checked291 : fastSearch 6 12 [0, 2, 4, 1, 7, 6, 5, 3] = out291 :=
  of_decide_eq_true checkedBatch290.2.1

theorem checked292 : fastSearch 6 12 [2, 0, 4, 1, 7, 6, 5, 3] = out292 :=
  of_decide_eq_true checkedBatch290.2.2.1

theorem next293 : fastNext 6 [0, 2, 1, 4, 3, 5, 6, 7] = [[[0, 2], [1, 4], [3], [5], [6], [7]], [[0, 2], [1], [4], [3, 5], [6], [7]], [[0], [2], [1, 4], [3, 5], [6], [7]], [[0, 2], [1, 4], [3, 5, 6], [7]], [[0, 2], [1, 4], [3, 5], [6, 7]], [[0], [2], [1], [4], [3], [5, 6, 7]], [[0, 2], [1, 4], [3], [5, 6, 7]], [[0, 2], [1], [4], [3, 5, 6, 7]], [[0], [2], [1, 4], [3, 5, 6, 7]], [[0, 2], [1, 4], [3, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch290.2.2.2.1

theorem checked294 : fastSearch 6 12 [4, 1, 0, 3, 2, 5, 6, 7] = out294 :=
  of_decide_eq_true checkedBatch290.2.2.2.2

def out295 : List Schedule := []

def out296 : List Schedule := []

def out297 : List Schedule := []

def out299 : List Schedule := []

private theorem checkedBatch295 :
    (decide (fastSearch 6 11 [1, 4, 0, 5, 3, 2, 6, 7] = out295) = true) ∧
    (decide (fastSearch 6 11 [1, 0, 4, 3, 5, 7, 6, 2] = out296) = true) ∧
    (decide (fastSearch 6 11 [1, 4, 0, 5, 3, 7, 6, 2] = out297) = true) ∧
    (decide (fastNext 6 [1, 0, 4, 3, 5, 2, 6, 7] = [[[1], [0, 4], [3, 5], [2], [6], [7]],
      [[1], [0], [4], [3], [5], [2, 6, 7]],
      [[1], [0, 4], [3, 5], [2, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 11 [4, 0, 3, 1, 5, 2, 6, 7] = out299) = true) := by decide +kernel

theorem checked295 : fastSearch 6 11 [1, 4, 0, 5, 3, 2, 6, 7] = out295 :=
  of_decide_eq_true checkedBatch295.1

theorem checked296 : fastSearch 6 11 [1, 0, 4, 3, 5, 7, 6, 2] = out296 :=
  of_decide_eq_true checkedBatch295.2.1

theorem checked297 : fastSearch 6 11 [1, 4, 0, 5, 3, 7, 6, 2] = out297 :=
  of_decide_eq_true checkedBatch295.2.2.1

theorem next298 : fastNext 6 [1, 0, 4, 3, 5, 2, 6, 7] = [[[1], [0, 4], [3, 5], [2], [6], [7]], [[1], [0], [4], [3], [5], [2, 6, 7]], [[1], [0, 4], [3, 5], [2, 6, 7]]] :=
  of_decide_eq_true checkedBatch295.2.2.2.1

theorem checked299 : fastSearch 6 11 [4, 0, 3, 1, 5, 2, 6, 7] = out299 :=
  of_decide_eq_true checkedBatch295.2.2.2.2

end MarkedDeterminantCoverage6
