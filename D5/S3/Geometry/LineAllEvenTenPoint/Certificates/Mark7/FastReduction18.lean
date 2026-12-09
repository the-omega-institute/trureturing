/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction18
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction18.checked360
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out360 : List Schedule := []

def out361 : List Schedule := []

def out362 : List Schedule := []

def out363 : List Schedule := []

def out364 : List Schedule := []

private theorem checkedBatch360 :
    (decide (fastSearch 7 9 [4, 1, 5, 0, 6, 2, 3, 7] = out360) = true) ∧
    (decide (fastSearch 7 9 [1, 5, 4, 0, 6, 2, 3, 7] = out361) = true) ∧
    (decide (fastSearch 7 9 [1, 4, 5, 6, 2, 0, 3, 7] = out362) = true) ∧
    (decide (fastSearch 7 9 [5, 4, 1, 6, 2, 0, 3, 7] = out363) = true) ∧
    (decide (fastSearch 7 9 [5, 4, 1, 0, 2, 6, 7, 3] = out364) = true) := by decide +kernel

theorem checked360 : fastSearch 7 9 [4, 1, 5, 0, 6, 2, 3, 7] = out360 :=
  of_decide_eq_true checkedBatch360.1

theorem checked361 : fastSearch 7 9 [1, 5, 4, 0, 6, 2, 3, 7] = out361 :=
  of_decide_eq_true checkedBatch360.2.1

theorem checked362 : fastSearch 7 9 [1, 4, 5, 6, 2, 0, 3, 7] = out362 :=
  of_decide_eq_true checkedBatch360.2.2.1

theorem checked363 : fastSearch 7 9 [5, 4, 1, 6, 2, 0, 3, 7] = out363 :=
  of_decide_eq_true checkedBatch360.2.2.2.1

theorem checked364 : fastSearch 7 9 [5, 4, 1, 0, 2, 6, 7, 3] = out364 :=
  of_decide_eq_true checkedBatch360.2.2.2.2

def out365 : List Schedule := []

def out366 : List Schedule := []

def out368 : List Schedule := []

def out369 : List Schedule := []

private theorem checkedBatch365 :
    (decide (fastSearch 7 9 [1, 4, 5, 6, 2, 0, 7, 3] = out365) = true) ∧
    (decide (fastSearch 7 9 [5, 4, 1, 6, 2, 0, 7, 3] = out366) = true) ∧
    (decide (fastNext 7 [1, 4, 5, 0, 2, 6, 3, 7] = [[[1, 4, 5], [0], [2], [6], [3], [7]],
      [[1, 4], [5], [0, 2], [6], [3], [7]],
      [[1], [4, 5], [0, 2], [6], [3], [7]],
      [[1, 4], [5], [0], [2, 6], [3], [7]],
      [[1], [4, 5], [0], [2, 6], [3], [7]],
      [[1], [4], [5], [0, 2, 6], [3], [7]],
      [[1, 4, 5], [0, 2, 6], [3], [7]],
      [[1, 4, 5], [0], [2], [6], [3, 7]],
      [[1], [4], [5], [0, 2, 6], [3, 7]],
      [[1, 4, 5], [0, 2, 6], [3, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 0, 5, 6, 3, 2, 7] = out368) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 5, 0, 6, 3, 2, 7] = out369) = true) := by decide +kernel

theorem checked365 : fastSearch 7 9 [1, 4, 5, 6, 2, 0, 7, 3] = out365 :=
  of_decide_eq_true checkedBatch365.1

theorem checked366 : fastSearch 7 9 [5, 4, 1, 6, 2, 0, 7, 3] = out366 :=
  of_decide_eq_true checkedBatch365.2.1

theorem next367 : fastNext 7 [1, 4, 5, 0, 2, 6, 3, 7] = [[[1, 4, 5], [0], [2], [6], [3], [7]], [[1, 4], [5], [0, 2], [6], [3], [7]], [[1], [4, 5], [0, 2], [6], [3], [7]], [[1, 4], [5], [0], [2, 6], [3], [7]], [[1], [4, 5], [0], [2, 6], [3], [7]], [[1], [4], [5], [0, 2, 6], [3], [7]], [[1, 4, 5], [0, 2, 6], [3], [7]], [[1, 4, 5], [0], [2], [6], [3, 7]], [[1], [4], [5], [0, 2, 6], [3, 7]], [[1, 4, 5], [0, 2, 6], [3, 7]]] :=
  of_decide_eq_true checkedBatch365.2.2.1

theorem checked368 : fastSearch 7 10 [1, 4, 0, 5, 6, 3, 2, 7] = out368 :=
  of_decide_eq_true checkedBatch365.2.2.2.1

theorem checked369 : fastSearch 7 10 [4, 1, 5, 0, 6, 3, 2, 7] = out369 :=
  of_decide_eq_true checkedBatch365.2.2.2.2

def out370 : List Schedule := []

def out371 : List Schedule := []

def out372 : List Schedule := []

def out373 : List Schedule := []

def out374 : List Schedule := []

private theorem checkedBatch370 :
    (decide (fastSearch 7 10 [4, 1, 5, 0, 3, 2, 7, 6] = out370) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 5, 0, 2, 7, 6, 3] = out371) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 0, 5, 7, 6, 3, 2] = out372) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 5, 0, 7, 6, 3, 2] = out373) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 5, 0, 7, 6, 3, 2] = out374) = true) := by decide +kernel

theorem checked370 : fastSearch 7 10 [4, 1, 5, 0, 3, 2, 7, 6] = out370 :=
  of_decide_eq_true checkedBatch370.1

theorem checked371 : fastSearch 7 10 [4, 1, 5, 0, 2, 7, 6, 3] = out371 :=
  of_decide_eq_true checkedBatch370.2.1

theorem checked372 : fastSearch 7 10 [4, 1, 0, 5, 7, 6, 3, 2] = out372 :=
  of_decide_eq_true checkedBatch370.2.2.1

theorem checked373 : fastSearch 7 10 [1, 4, 5, 0, 7, 6, 3, 2] = out373 :=
  of_decide_eq_true checkedBatch370.2.2.2.1

theorem checked374 : fastSearch 7 10 [4, 1, 5, 0, 7, 6, 3, 2] = out374 :=
  of_decide_eq_true checkedBatch370.2.2.2.2

def out376 : List Schedule := []

def out377 : List Schedule := []

def out378 : List Schedule := []

def out379 : List Schedule := []

private theorem checkedBatch375 :
    (decide (fastNext 7 [1, 4, 0, 5, 2, 3, 6, 7] = [[[1, 4], [0, 5], [2], [3], [6], [7]],
      [[1, 4], [0], [5], [2, 3], [6], [7]],
      [[1], [4], [0, 5], [2, 3], [6], [7]],
      [[1, 4], [0], [5], [2], [3, 6], [7]],
      [[1], [4], [0, 5], [2], [3, 6], [7]],
      [[1], [4], [0], [5], [2, 3, 6], [7]],
      [[1, 4], [0, 5], [2, 3, 6], [7]],
      [[1, 4], [0, 5], [2, 3], [6, 7]],
      [[1, 4], [0, 5], [2], [3, 6, 7]],
      [[1, 4], [0], [5], [2, 3, 6, 7]],
      [[1], [4], [0, 5], [2, 3, 6, 7]],
      [[1, 4], [0, 5], [2, 3, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 2, 0, 5, 6, 3, 7] = out376) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 5, 2, 0, 6, 3, 7] = out377) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 0, 2, 6, 5, 3, 7] = out378) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 0, 6, 5, 2, 3, 7] = out379) = true) := by decide +kernel

theorem next375 : fastNext 7 [1, 4, 0, 5, 2, 3, 6, 7] = [[[1, 4], [0, 5], [2], [3], [6], [7]], [[1, 4], [0], [5], [2, 3], [6], [7]], [[1], [4], [0, 5], [2, 3], [6], [7]], [[1, 4], [0], [5], [2], [3, 6], [7]], [[1], [4], [0, 5], [2], [3, 6], [7]], [[1], [4], [0], [5], [2, 3, 6], [7]], [[1, 4], [0, 5], [2, 3, 6], [7]], [[1, 4], [0, 5], [2, 3], [6, 7]], [[1, 4], [0, 5], [2], [3, 6, 7]], [[1, 4], [0], [5], [2, 3, 6, 7]], [[1], [4], [0, 5], [2, 3, 6, 7]], [[1, 4], [0, 5], [2, 3, 6, 7]]] :=
  of_decide_eq_true checkedBatch375.1

theorem checked376 : fastSearch 7 10 [4, 1, 2, 0, 5, 6, 3, 7] = out376 :=
  of_decide_eq_true checkedBatch375.2.1

theorem checked377 : fastSearch 7 10 [1, 4, 5, 2, 0, 6, 3, 7] = out377 :=
  of_decide_eq_true checkedBatch375.2.2.1

theorem checked378 : fastSearch 7 10 [4, 1, 0, 2, 6, 5, 3, 7] = out378 :=
  of_decide_eq_true checkedBatch375.2.2.2.1

theorem checked379 : fastSearch 7 10 [1, 4, 0, 6, 5, 2, 3, 7] = out379 :=
  of_decide_eq_true checkedBatch375.2.2.2.2

end MarkedDeterminantCoverage7
