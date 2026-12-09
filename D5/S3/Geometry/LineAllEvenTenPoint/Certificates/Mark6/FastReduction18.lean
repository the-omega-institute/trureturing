/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction18
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction18.checked360
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out360 : List Schedule := []

def out361 : List Schedule := []

def out362 : List Schedule := []

def out363 : List Schedule := []

def out364 : List Schedule := []

private theorem checkedBatch360 :
    (decide (fastSearch 6 12 [1, 5, 3, 2, 0, 4, 7, 6] = out360) = true) ∧
    (decide (fastSearch 6 12 [1, 0, 2, 3, 5, 7, 6, 4] = out361) = true) ∧
    (decide (fastSearch 6 12 [1, 3, 2, 0, 5, 7, 6, 4] = out362) = true) ∧
    (decide (fastSearch 6 12 [1, 2, 0, 5, 3, 7, 6, 4] = out363) = true) ∧
    (decide (fastSearch 6 12 [1, 0, 5, 3, 2, 7, 6, 4] = out364) = true) := by decide +kernel

theorem checked360 : fastSearch 6 12 [1, 5, 3, 2, 0, 4, 7, 6] = out360 :=
  of_decide_eq_true checkedBatch360.1

theorem checked361 : fastSearch 6 12 [1, 0, 2, 3, 5, 7, 6, 4] = out361 :=
  of_decide_eq_true checkedBatch360.2.1

theorem checked362 : fastSearch 6 12 [1, 3, 2, 0, 5, 7, 6, 4] = out362 :=
  of_decide_eq_true checkedBatch360.2.2.1

theorem checked363 : fastSearch 6 12 [1, 2, 0, 5, 3, 7, 6, 4] = out363 :=
  of_decide_eq_true checkedBatch360.2.2.2.1

theorem checked364 : fastSearch 6 12 [1, 0, 5, 3, 2, 7, 6, 4] = out364 :=
  of_decide_eq_true checkedBatch360.2.2.2.2

def out365 : List Schedule := []

def out367 : List Schedule := []

def out368 : List Schedule := []

def out369 : List Schedule := []

private theorem checkedBatch365 :
    (decide (fastSearch 6 12 [1, 5, 3, 2, 0, 7, 6, 4] = out365) = true) ∧
    (decide (fastNext 6 [1, 0, 2, 3, 5, 4, 6, 7] = [[[1], [0, 2, 3], [5], [4], [6], [7]],
      [[1], [0, 2], [3, 5], [4], [6], [7]],
      [[1], [0], [2, 3, 5], [4], [6], [7]],
      [[1], [0, 2, 3], [5], [4, 6], [7]],
      [[1], [0], [2, 3, 5], [4, 6], [7]],
      [[1], [0, 2, 3, 5], [4, 6], [7]],
      [[1], [0, 2, 3], [5], [4], [6, 7]],
      [[1], [0], [2, 3, 5], [4], [6, 7]],
      [[1], [0, 2, 3, 5], [4], [6, 7]],
      [[1], [0], [2], [3], [5], [4, 6, 7]],
      [[1], [0, 2, 3], [5], [4, 6, 7]],
      [[1], [0, 2], [3, 5], [4, 6, 7]],
      [[1], [0], [2, 3, 5], [4, 6, 7]],
      [[1], [0, 2, 3, 5], [4, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 10 [3, 2, 5, 0, 1, 4, 6, 7] = out367) = true) ∧
    (decide (fastSearch 6 10 [3, 2, 0, 5, 4, 1, 6, 7] = out368) = true) ∧
    (decide (fastSearch 6 10 [2, 3, 5, 0, 4, 1, 6, 7] = out369) = true) := by decide +kernel

theorem checked365 : fastSearch 6 12 [1, 5, 3, 2, 0, 7, 6, 4] = out365 :=
  of_decide_eq_true checkedBatch365.1

theorem next366 : fastNext 6 [1, 0, 2, 3, 5, 4, 6, 7] = [[[1], [0, 2, 3], [5], [4], [6], [7]], [[1], [0, 2], [3, 5], [4], [6], [7]], [[1], [0], [2, 3, 5], [4], [6], [7]], [[1], [0, 2, 3], [5], [4, 6], [7]], [[1], [0], [2, 3, 5], [4, 6], [7]], [[1], [0, 2, 3, 5], [4, 6], [7]], [[1], [0, 2, 3], [5], [4], [6, 7]], [[1], [0], [2, 3, 5], [4], [6, 7]], [[1], [0, 2, 3, 5], [4], [6, 7]], [[1], [0], [2], [3], [5], [4, 6, 7]], [[1], [0, 2, 3], [5], [4, 6, 7]], [[1], [0, 2], [3, 5], [4, 6, 7]], [[1], [0], [2, 3, 5], [4, 6, 7]], [[1], [0, 2, 3, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch365.2.1

theorem checked367 : fastSearch 6 10 [3, 2, 5, 0, 1, 4, 6, 7] = out367 :=
  of_decide_eq_true checkedBatch365.2.2.1

theorem checked368 : fastSearch 6 10 [3, 2, 0, 5, 4, 1, 6, 7] = out368 :=
  of_decide_eq_true checkedBatch365.2.2.2.1

theorem checked369 : fastSearch 6 10 [2, 3, 5, 0, 4, 1, 6, 7] = out369 :=
  of_decide_eq_true checkedBatch365.2.2.2.2

def out370 : List Schedule := []

def out371 : List Schedule := []

def out372 : List Schedule := []

def out373 : List Schedule := []

def out374 : List Schedule := []

private theorem checkedBatch370 :
    (decide (fastSearch 6 10 [3, 2, 5, 0, 6, 4, 1, 7] = out370) = true) ∧
    (decide (fastSearch 6 10 [3, 2, 5, 0, 4, 1, 7, 6] = out371) = true) ∧
    (decide (fastSearch 6 10 [2, 3, 0, 5, 1, 7, 6, 4] = out372) = true) ∧
    (decide (fastSearch 6 10 [3, 2, 5, 0, 1, 7, 6, 4] = out373) = true) ∧
    (decide (fastSearch 6 10 [3, 2, 0, 5, 7, 6, 4, 1] = out374) = true) := by decide +kernel

theorem checked370 : fastSearch 6 10 [3, 2, 5, 0, 6, 4, 1, 7] = out370 :=
  of_decide_eq_true checkedBatch370.1

theorem checked371 : fastSearch 6 10 [3, 2, 5, 0, 4, 1, 7, 6] = out371 :=
  of_decide_eq_true checkedBatch370.2.1

theorem checked372 : fastSearch 6 10 [2, 3, 0, 5, 1, 7, 6, 4] = out372 :=
  of_decide_eq_true checkedBatch370.2.2.1

theorem checked373 : fastSearch 6 10 [3, 2, 5, 0, 1, 7, 6, 4] = out373 :=
  of_decide_eq_true checkedBatch370.2.2.2.1

theorem checked374 : fastSearch 6 10 [3, 2, 0, 5, 7, 6, 4, 1] = out374 :=
  of_decide_eq_true checkedBatch370.2.2.2.2

def out375 : List Schedule := []

def out376 : List Schedule := []

def out378 : List Schedule := []

def out379 : List Schedule := []

private theorem checkedBatch375 :
    (decide (fastSearch 6 10 [2, 3, 5, 0, 7, 6, 4, 1] = out375) = true) ∧
    (decide (fastSearch 6 10 [3, 2, 5, 0, 7, 6, 4, 1] = out376) = true) ∧
    (decide (fastNext 6 [2, 3, 0, 5, 1, 4, 6, 7] = [[[2, 3], [0, 5], [1], [4], [6], [7]],
      [[2, 3], [0], [5], [1, 4], [6], [7]],
      [[2], [3], [0, 5], [1, 4], [6], [7]],
      [[2, 3], [0, 5], [1, 4, 6], [7]],
      [[2, 3], [0, 5], [1, 4], [6, 7]],
      [[2], [3], [0], [5], [1], [4, 6, 7]],
      [[2, 3], [0, 5], [1], [4, 6, 7]],
      [[2, 3], [0], [5], [1, 4, 6, 7]],
      [[2], [3], [0, 5], [1, 4, 6, 7]],
      [[2, 3], [0, 5], [1, 4, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 11 [2, 0, 3, 1, 5, 7, 6, 4] = out378) = true) ∧
    (decide (fastSearch 6 11 [2, 3, 0, 5, 1, 7, 6, 4] = out379) = true) := by decide +kernel

theorem checked375 : fastSearch 6 10 [2, 3, 5, 0, 7, 6, 4, 1] = out375 :=
  of_decide_eq_true checkedBatch375.1

theorem checked376 : fastSearch 6 10 [3, 2, 5, 0, 7, 6, 4, 1] = out376 :=
  of_decide_eq_true checkedBatch375.2.1

theorem next377 : fastNext 6 [2, 3, 0, 5, 1, 4, 6, 7] = [[[2, 3], [0, 5], [1], [4], [6], [7]], [[2, 3], [0], [5], [1, 4], [6], [7]], [[2], [3], [0, 5], [1, 4], [6], [7]], [[2, 3], [0, 5], [1, 4, 6], [7]], [[2, 3], [0, 5], [1, 4], [6, 7]], [[2], [3], [0], [5], [1], [4, 6, 7]], [[2, 3], [0, 5], [1], [4, 6, 7]], [[2, 3], [0], [5], [1, 4, 6, 7]], [[2], [3], [0, 5], [1, 4, 6, 7]], [[2, 3], [0, 5], [1, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch375.2.2.1

theorem checked378 : fastSearch 6 11 [2, 0, 3, 1, 5, 7, 6, 4] = out378 :=
  of_decide_eq_true checkedBatch375.2.2.2.1

theorem checked379 : fastSearch 6 11 [2, 3, 0, 5, 1, 7, 6, 4] = out379 :=
  of_decide_eq_true checkedBatch375.2.2.2.2

end MarkedDeterminantCoverage6
