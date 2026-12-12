/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction18
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction18.checked360
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out360 : List Schedule := []

def out361 : List Schedule := []

def out362 : List Schedule := []

def out364 : List Schedule := []

private theorem checkedBatch360 :
    (decide (fastSearch 0 10 [5, 2, 0, 1, 6, 7, 4, 3] = out360) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 2, 6, 1, 7, 4, 3] = out361) = true) ∧
    (decide (fastSearch 0 10 [5, 2, 0, 6, 1, 7, 4, 3] = out362) = true) ∧
    (decide (fastNext 0 [0, 2, 5, 1, 6, 3, 4, 7] = [[[0], [2, 5], [1, 6], [3], [4], [7]],
      [[0], [2, 5], [1], [6], [3, 4], [7]],
      [[0], [2], [5], [1, 6], [3, 4], [7]],
      [[0, 2, 5], [1, 6], [3, 4], [7]],
      [[0], [2, 5], [1], [6], [3], [4, 7]],
      [[0], [2], [5], [1, 6], [3], [4, 7]],
      [[0, 2, 5], [1, 6], [3], [4, 7]],
      [[0], [2], [5], [1], [6], [3, 4, 7]],
      [[0, 2], [5], [1], [6], [3, 4, 7]],
      [[0, 2, 5], [1], [6], [3, 4, 7]],
      [[0], [2, 5], [1, 6], [3, 4, 7]],
      [[0, 2, 5], [1, 6], [3, 4, 7]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 2, 3, 1, 6, 7, 4] = out364) = true) := by decide +kernel

theorem checked360 : fastSearch 0 10 [5, 2, 0, 1, 6, 7, 4, 3] = out360 :=
  of_decide_eq_true checkedBatch360.1

theorem checked361 : fastSearch 0 10 [0, 5, 2, 6, 1, 7, 4, 3] = out361 :=
  of_decide_eq_true checkedBatch360.2.1

theorem checked362 : fastSearch 0 10 [5, 2, 0, 6, 1, 7, 4, 3] = out362 :=
  of_decide_eq_true checkedBatch360.2.2.1

theorem next363 : fastNext 0 [0, 2, 5, 1, 6, 3, 4, 7] = [[[0], [2, 5], [1, 6], [3], [4], [7]], [[0], [2, 5], [1], [6], [3, 4], [7]], [[0], [2], [5], [1, 6], [3, 4], [7]], [[0, 2, 5], [1, 6], [3, 4], [7]], [[0], [2, 5], [1], [6], [3], [4, 7]], [[0], [2], [5], [1, 6], [3], [4, 7]], [[0, 2, 5], [1, 6], [3], [4, 7]], [[0], [2], [5], [1], [6], [3, 4, 7]], [[0, 2], [5], [1], [6], [3, 4, 7]], [[0, 2, 5], [1], [6], [3, 4, 7]], [[0], [2, 5], [1, 6], [3, 4, 7]], [[0, 2, 5], [1, 6], [3, 4, 7]]] :=
  of_decide_eq_true checkedBatch360.2.2.2.1

theorem checked364 : fastSearch 0 10 [0, 5, 2, 3, 1, 6, 7, 4] = out364 :=
  of_decide_eq_true checkedBatch360.2.2.2.2

def out365 : List Schedule := []

def out366 : List Schedule := []

def out367 : List Schedule := []

def out368 : List Schedule := []

def out369 : List Schedule := []

private theorem checkedBatch365 :
    (decide (fastSearch 0 10 [0, 2, 5, 6, 3, 1, 7, 4] = out365) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 5, 6, 3, 1, 7, 4] = out366) = true) ∧
    (decide (fastSearch 0 10 [5, 2, 0, 6, 3, 1, 7, 4] = out367) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 2, 1, 3, 7, 6, 4] = out368) = true) ∧
    (decide (fastSearch 0 10 [5, 2, 0, 3, 1, 7, 6, 4] = out369) = true) := by decide +kernel

theorem checked365 : fastSearch 0 10 [0, 2, 5, 6, 3, 1, 7, 4] = out365 :=
  of_decide_eq_true checkedBatch365.1

theorem checked366 : fastSearch 0 10 [2, 0, 5, 6, 3, 1, 7, 4] = out366 :=
  of_decide_eq_true checkedBatch365.2.1

theorem checked367 : fastSearch 0 10 [5, 2, 0, 6, 3, 1, 7, 4] = out367 :=
  of_decide_eq_true checkedBatch365.2.2.1

theorem checked368 : fastSearch 0 10 [0, 5, 2, 1, 3, 7, 6, 4] = out368 :=
  of_decide_eq_true checkedBatch365.2.2.2.1

theorem checked369 : fastSearch 0 10 [5, 2, 0, 3, 1, 7, 6, 4] = out369 :=
  of_decide_eq_true checkedBatch365.2.2.2.2

def out370 : List Schedule := []

def out371 : List Schedule := []

def out372 : List Schedule := []

def out373 : List Schedule := []

def out374 : List Schedule := []

private theorem checkedBatch370 :
    (decide (fastSearch 0 10 [0, 2, 5, 1, 7, 6, 3, 4] = out370) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 5, 1, 7, 6, 3, 4] = out371) = true) ∧
    (decide (fastSearch 0 10 [5, 2, 0, 1, 7, 6, 3, 4] = out372) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 5, 7, 6, 3, 1, 4] = out373) = true) ∧
    (decide (fastSearch 0 10 [5, 2, 0, 7, 6, 3, 1, 4] = out374) = true) := by decide +kernel

theorem checked370 : fastSearch 0 10 [0, 2, 5, 1, 7, 6, 3, 4] = out370 :=
  of_decide_eq_true checkedBatch370.1

theorem checked371 : fastSearch 0 10 [2, 0, 5, 1, 7, 6, 3, 4] = out371 :=
  of_decide_eq_true checkedBatch370.2.1

theorem checked372 : fastSearch 0 10 [5, 2, 0, 1, 7, 6, 3, 4] = out372 :=
  of_decide_eq_true checkedBatch370.2.2.1

theorem checked373 : fastSearch 0 10 [2, 0, 5, 7, 6, 3, 1, 4] = out373 :=
  of_decide_eq_true checkedBatch370.2.2.2.1

theorem checked374 : fastSearch 0 10 [5, 2, 0, 7, 6, 3, 1, 4] = out374 :=
  of_decide_eq_true checkedBatch370.2.2.2.2

def out376 : List Schedule := []

def out377 : List Schedule := []

def out378 : List Schedule := []

def out379 : List Schedule := []

private theorem checkedBatch375 :
    (decide (fastNext 0 [0, 2, 5, 1, 3, 6, 7, 4] = [[[0], [2, 5], [1, 3], [6], [7], [4]],
      [[0], [2, 5], [1], [3, 6], [7], [4]],
      [[0], [2], [5], [1, 3, 6], [7], [4]],
      [[0, 2], [5], [1, 3, 6], [7], [4]],
      [[0, 2, 5], [1, 3, 6], [7], [4]],
      [[0], [2, 5], [1], [3], [6, 7], [4]],
      [[0], [2], [5], [1, 3], [6, 7], [4]],
      [[0, 2, 5], [1, 3], [6, 7], [4]],
      [[0], [2], [5], [1], [3, 6, 7], [4]],
      [[0, 2], [5], [1], [3, 6, 7], [4]],
      [[0, 2, 5], [1], [3, 6, 7], [4]],
      [[0, 2], [5], [1, 3, 6, 7], [4]],
      [[0, 2, 5], [1, 3, 6, 7], [4]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 6, 5, 1, 3, 7, 4] = out376) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 6, 5, 1, 3, 7, 4] = out377) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 2, 1, 7, 6, 3, 4] = out378) = true) ∧
    (decide (fastSearch 0 9 [0, 2, 5, 7, 6, 1, 3, 4] = out379) = true) := by decide +kernel

theorem next375 : fastNext 0 [0, 2, 5, 1, 3, 6, 7, 4] = [[[0], [2, 5], [1, 3], [6], [7], [4]], [[0], [2, 5], [1], [3, 6], [7], [4]], [[0], [2], [5], [1, 3, 6], [7], [4]], [[0, 2], [5], [1, 3, 6], [7], [4]], [[0, 2, 5], [1, 3, 6], [7], [4]], [[0], [2, 5], [1], [3], [6, 7], [4]], [[0], [2], [5], [1, 3], [6, 7], [4]], [[0, 2, 5], [1, 3], [6, 7], [4]], [[0], [2], [5], [1], [3, 6, 7], [4]], [[0, 2], [5], [1], [3, 6, 7], [4]], [[0, 2, 5], [1], [3, 6, 7], [4]], [[0, 2], [5], [1, 3, 6, 7], [4]], [[0, 2, 5], [1, 3, 6, 7], [4]]] :=
  of_decide_eq_true checkedBatch375.1

theorem checked376 : fastSearch 0 10 [0, 2, 6, 5, 1, 3, 7, 4] = out376 :=
  of_decide_eq_true checkedBatch375.2.1

theorem checked377 : fastSearch 0 10 [2, 0, 6, 5, 1, 3, 7, 4] = out377 :=
  of_decide_eq_true checkedBatch375.2.2.1

theorem checked378 : fastSearch 0 9 [0, 5, 2, 1, 7, 6, 3, 4] = out378 :=
  of_decide_eq_true checkedBatch375.2.2.2.1

theorem checked379 : fastSearch 0 9 [0, 2, 5, 7, 6, 1, 3, 4] = out379 :=
  of_decide_eq_true checkedBatch375.2.2.2.2

end MarkedDeterminantCoverage0
