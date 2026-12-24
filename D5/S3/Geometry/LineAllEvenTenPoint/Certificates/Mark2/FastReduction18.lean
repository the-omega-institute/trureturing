/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction18
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction18.checked360
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out360 : List Schedule := []

def out362 : List Schedule := []

def out363 : List Schedule := []

private theorem checkedBatch360 :
    (decide (fastSearch 2 10 [6, 1, 2, 5, 3, 0, 7, 4] = out360) = true) ∧
    (decide (fastNext 2 [1, 6, 2, 0, 3, 5, 4, 7] = [[[1, 6], [2], [0, 3], [5], [4], [7]],
      [[1, 6], [2], [0], [3, 5], [4], [7]],
      [[1], [6], [2], [0, 3, 5], [4], [7]],
      [[1, 6], [2], [0], [3], [5], [4, 7]],
      [[1], [6], [2], [0, 3], [5], [4, 7]],
      [[1], [6], [2], [0], [3, 5], [4, 7]],
      [[1, 6], [2], [0, 3, 5], [4, 7]]]) = true) ∧
    (decide (fastSearch 2 11 [1, 0, 2, 6, 5, 3, 7, 4] = out362) = true) ∧
    (decide (fastSearch 2 11 [1, 6, 2, 0, 5, 3, 7, 4] = out363) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 6, 3, 5, 4, 7] = [[[1], [0, 2, 6], [3], [5], [4], [7]],
      [[1], [0], [2], [6], [3, 5], [4, 7]],
      [[1], [0, 2, 6], [3, 5], [4, 7]]]) = true) := by decide +kernel

theorem checked360 : fastSearch 2 10 [6, 1, 2, 5, 3, 0, 7, 4] = out360 :=
  of_decide_eq_true checkedBatch360.1

theorem next361 : fastNext 2 [1, 6, 2, 0, 3, 5, 4, 7] = [[[1, 6], [2], [0, 3], [5], [4], [7]], [[1, 6], [2], [0], [3, 5], [4], [7]], [[1], [6], [2], [0, 3, 5], [4], [7]], [[1, 6], [2], [0], [3], [5], [4, 7]], [[1], [6], [2], [0, 3], [5], [4, 7]], [[1], [6], [2], [0], [3, 5], [4, 7]], [[1, 6], [2], [0, 3, 5], [4, 7]]] :=
  of_decide_eq_true checkedBatch360.2.1

theorem checked362 : fastSearch 2 11 [1, 0, 2, 6, 5, 3, 7, 4] = out362 :=
  of_decide_eq_true checkedBatch360.2.2.1

theorem checked363 : fastSearch 2 11 [1, 6, 2, 0, 5, 3, 7, 4] = out363 :=
  of_decide_eq_true checkedBatch360.2.2.2.1

theorem next364 : fastNext 2 [1, 0, 2, 6, 3, 5, 4, 7] = [[[1], [0, 2, 6], [3], [5], [4], [7]], [[1], [0], [2], [6], [3, 5], [4, 7]], [[1], [0, 2, 6], [3, 5], [4, 7]]] :=
  of_decide_eq_true checkedBatch360.2.2.2.2

def out365 : List Schedule := []

def out366 : List Schedule := []

def out367 : List Schedule := []

def out368 : List Schedule := []

def out369 : List Schedule := []

private theorem checkedBatch365 :
    (decide (fastSearch 2 12 [6, 3, 2, 1, 0, 5, 4, 7] = out365) = true) ∧
    (decide (fastSearch 2 12 [1, 0, 2, 3, 6, 5, 7, 4] = out366) = true) ∧
    (decide (fastSearch 2 12 [3, 2, 1, 0, 6, 5, 7, 4] = out367) = true) ∧
    (decide (fastSearch 2 11 [0, 6, 2, 1, 3, 5, 7, 4] = out368) = true) ∧
    (decide (fastSearch 2 11 [6, 2, 1, 0, 5, 3, 7, 4] = out369) = true) := by decide +kernel

theorem checked365 : fastSearch 2 12 [6, 3, 2, 1, 0, 5, 4, 7] = out365 :=
  of_decide_eq_true checkedBatch365.1

theorem checked366 : fastSearch 2 12 [1, 0, 2, 3, 6, 5, 7, 4] = out366 :=
  of_decide_eq_true checkedBatch365.2.1

theorem checked367 : fastSearch 2 12 [3, 2, 1, 0, 6, 5, 7, 4] = out367 :=
  of_decide_eq_true checkedBatch365.2.2.1

theorem checked368 : fastSearch 2 11 [0, 6, 2, 1, 3, 5, 7, 4] = out368 :=
  of_decide_eq_true checkedBatch365.2.2.2.1

theorem checked369 : fastSearch 2 11 [6, 2, 1, 0, 5, 3, 7, 4] = out369 :=
  of_decide_eq_true checkedBatch365.2.2.2.2

def out370 : List Schedule := []

def out371 : List Schedule := []

def out372 : List Schedule := []

def out373 : List Schedule := []

def out374 : List Schedule := []

private theorem checkedBatch370 :
    (decide (fastSearch 2 11 [1, 0, 2, 6, 3, 7, 5, 4] = out370) = true) ∧
    (decide (fastSearch 2 11 [6, 2, 1, 0, 3, 7, 5, 4] = out371) = true) ∧
    (decide (fastSearch 2 11 [0, 1, 2, 6, 7, 5, 3, 4] = out372) = true) ∧
    (decide (fastSearch 2 11 [0, 2, 1, 6, 7, 5, 3, 4] = out373) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 0, 6, 7, 5, 3, 4] = out374) = true) := by decide +kernel

theorem checked370 : fastSearch 2 11 [1, 0, 2, 6, 3, 7, 5, 4] = out370 :=
  of_decide_eq_true checkedBatch370.1

theorem checked371 : fastSearch 2 11 [6, 2, 1, 0, 3, 7, 5, 4] = out371 :=
  of_decide_eq_true checkedBatch370.2.1

theorem checked372 : fastSearch 2 11 [0, 1, 2, 6, 7, 5, 3, 4] = out372 :=
  of_decide_eq_true checkedBatch370.2.2.1

theorem checked373 : fastSearch 2 11 [0, 2, 1, 6, 7, 5, 3, 4] = out373 :=
  of_decide_eq_true checkedBatch370.2.2.2.1

theorem checked374 : fastSearch 2 11 [2, 1, 0, 6, 7, 5, 3, 4] = out374 :=
  of_decide_eq_true checkedBatch370.2.2.2.2

def out375 : List Schedule := []

def out376 : List Schedule := []

def out377 : List Schedule := []

def out379 : List Schedule := []

private theorem checkedBatch375 :
    (decide (fastSearch 2 11 [0, 1, 6, 2, 7, 5, 3, 4] = out375) = true) ∧
    (decide (fastSearch 2 11 [0, 6, 2, 1, 7, 5, 3, 4] = out376) = true) ∧
    (decide (fastSearch 2 11 [6, 2, 1, 0, 7, 5, 3, 4] = out377) = true) ∧
    (decide (fastNext 2 [0, 1, 2, 6, 3, 5, 7, 4] = [[[0], [1, 2, 6], [3], [5], [7], [4]],
      [[0, 1], [2], [6], [3, 5], [7], [4]],
      [[0, 1, 2, 6], [3, 5], [7], [4]],
      [[0, 1], [2], [6], [3], [5, 7], [4]],
      [[0, 1, 2, 6], [3], [5, 7], [4]],
      [[0], [1], [2], [6], [3, 5, 7], [4]],
      [[0], [1, 2], [6], [3, 5, 7], [4]],
      [[0, 1, 2], [6], [3, 5, 7], [4]],
      [[0], [1], [2, 6], [3, 5, 7], [4]],
      [[0], [1, 2, 6], [3, 5, 7], [4]],
      [[0, 1, 2, 6], [3, 5, 7], [4]]]) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 6, 0, 5, 3, 7, 4] = out379) = true) := by decide +kernel

theorem checked375 : fastSearch 2 11 [0, 1, 6, 2, 7, 5, 3, 4] = out375 :=
  of_decide_eq_true checkedBatch375.1

theorem checked376 : fastSearch 2 11 [0, 6, 2, 1, 7, 5, 3, 4] = out376 :=
  of_decide_eq_true checkedBatch375.2.1

theorem checked377 : fastSearch 2 11 [6, 2, 1, 0, 7, 5, 3, 4] = out377 :=
  of_decide_eq_true checkedBatch375.2.2.1

theorem next378 : fastNext 2 [0, 1, 2, 6, 3, 5, 7, 4] = [[[0], [1, 2, 6], [3], [5], [7], [4]], [[0, 1], [2], [6], [3, 5], [7], [4]], [[0, 1, 2, 6], [3, 5], [7], [4]], [[0, 1], [2], [6], [3], [5, 7], [4]], [[0, 1, 2, 6], [3], [5, 7], [4]], [[0], [1], [2], [6], [3, 5, 7], [4]], [[0], [1, 2], [6], [3, 5, 7], [4]], [[0, 1, 2], [6], [3, 5, 7], [4]], [[0], [1], [2, 6], [3, 5, 7], [4]], [[0], [1, 2, 6], [3, 5, 7], [4]], [[0, 1, 2, 6], [3, 5, 7], [4]]] :=
  of_decide_eq_true checkedBatch375.2.2.2.1

theorem checked379 : fastSearch 2 11 [2, 1, 6, 0, 5, 3, 7, 4] = out379 :=
  of_decide_eq_true checkedBatch375.2.2.2.2

end MarkedDeterminantCoverage2
