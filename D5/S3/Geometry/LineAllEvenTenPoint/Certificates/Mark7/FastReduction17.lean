/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction17
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction17.checked340
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out340 : List Schedule := []

def out341 : List Schedule := []

def out342 : List Schedule := []

def out344 : List Schedule := []

private theorem checkedBatch340 :
    (decide (fastSearch 7 11 [2, 1, 0, 5, 4, 7, 6, 3] = out340) = true) ∧
    (decide (fastSearch 7 11 [1, 2, 5, 4, 0, 7, 6, 3] = out341) = true) ∧
    (decide (fastSearch 7 11 [2, 1, 5, 4, 0, 7, 6, 3] = out342) = true) ∧
    (decide (fastNext 7 [1, 2, 0, 4, 5, 3, 6, 7] = [[[1, 2], [0, 4], [5], [3], [6], [7]],
      [[1, 2], [0], [4, 5], [3], [6], [7]],
      [[1], [2], [0, 4, 5], [3], [6], [7]],
      [[1, 2], [0], [4], [5], [3, 6], [7]],
      [[1], [2], [0, 4], [5], [3, 6], [7]],
      [[1], [2], [0], [4, 5], [3, 6], [7]],
      [[1, 2], [0, 4, 5], [3, 6], [7]],
      [[1], [2], [0, 4, 5], [3], [6, 7]],
      [[1, 2], [0, 4], [5], [3, 6, 7]],
      [[1, 2], [0], [4, 5], [3, 6, 7]],
      [[1], [2], [0, 4, 5], [3, 6, 7]],
      [[1, 2], [0, 4, 5], [3, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 9 [4, 5, 1, 2, 0, 3, 6, 7] = out344) = true) := by decide +kernel

theorem checked340 : fastSearch 7 11 [2, 1, 0, 5, 4, 7, 6, 3] = out340 :=
  of_decide_eq_true checkedBatch340.1

theorem checked341 : fastSearch 7 11 [1, 2, 5, 4, 0, 7, 6, 3] = out341 :=
  of_decide_eq_true checkedBatch340.2.1

theorem checked342 : fastSearch 7 11 [2, 1, 5, 4, 0, 7, 6, 3] = out342 :=
  of_decide_eq_true checkedBatch340.2.2.1

theorem next343 : fastNext 7 [1, 2, 0, 4, 5, 3, 6, 7] = [[[1, 2], [0, 4], [5], [3], [6], [7]], [[1, 2], [0], [4, 5], [3], [6], [7]], [[1], [2], [0, 4, 5], [3], [6], [7]], [[1, 2], [0], [4], [5], [3, 6], [7]], [[1], [2], [0, 4], [5], [3, 6], [7]], [[1], [2], [0], [4, 5], [3, 6], [7]], [[1, 2], [0, 4, 5], [3, 6], [7]], [[1], [2], [0, 4, 5], [3], [6, 7]], [[1, 2], [0, 4], [5], [3, 6, 7]], [[1, 2], [0], [4, 5], [3, 6, 7]], [[1], [2], [0, 4, 5], [3, 6, 7]], [[1, 2], [0, 4, 5], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch340.2.2.2.1

theorem checked344 : fastSearch 7 9 [4, 5, 1, 2, 0, 3, 6, 7] = out344 :=
  of_decide_eq_true checkedBatch340.2.2.2.2

def out345 : List Schedule := []

def out346 : List Schedule := []

def out347 : List Schedule := []

def out348 : List Schedule := []

def out349 : List Schedule := []

private theorem checkedBatch345 :
    (decide (fastSearch 7 9 [4, 5, 1, 0, 3, 2, 6, 7] = out345) = true) ∧
    (decide (fastSearch 7 9 [4, 1, 5, 3, 2, 0, 6, 7] = out346) = true) ∧
    (decide (fastSearch 7 9 [4, 5, 1, 0, 2, 6, 3, 7] = out347) = true) ∧
    (decide (fastSearch 7 9 [4, 1, 5, 0, 6, 3, 2, 7] = out348) = true) ∧
    (decide (fastSearch 7 9 [4, 1, 5, 3, 2, 0, 7, 6] = out349) = true) := by decide +kernel

theorem checked345 : fastSearch 7 9 [4, 5, 1, 0, 3, 2, 6, 7] = out345 :=
  of_decide_eq_true checkedBatch345.1

theorem checked346 : fastSearch 7 9 [4, 1, 5, 3, 2, 0, 6, 7] = out346 :=
  of_decide_eq_true checkedBatch345.2.1

theorem checked347 : fastSearch 7 9 [4, 5, 1, 0, 2, 6, 3, 7] = out347 :=
  of_decide_eq_true checkedBatch345.2.2.1

theorem checked348 : fastSearch 7 9 [4, 1, 5, 0, 6, 3, 2, 7] = out348 :=
  of_decide_eq_true checkedBatch345.2.2.2.1

theorem checked349 : fastSearch 7 9 [4, 1, 5, 3, 2, 0, 7, 6] = out349 :=
  of_decide_eq_true checkedBatch345.2.2.2.2

def out350 : List Schedule := []

def out351 : List Schedule := []

def out352 : List Schedule := []

def out353 : List Schedule := []

private theorem checkedBatch350 :
    (decide (fastSearch 7 9 [4, 5, 1, 2, 0, 7, 6, 3] = out350) = true) ∧
    (decide (fastSearch 7 9 [4, 5, 1, 0, 7, 6, 3, 2] = out351) = true) ∧
    (decide (fastSearch 7 9 [4, 1, 5, 7, 6, 3, 2, 0] = out352) = true) ∧
    (decide (fastSearch 7 9 [4, 5, 1, 7, 6, 3, 2, 0] = out353) = true) ∧
    (decide (fastNext 7 [4, 1, 5, 0, 2, 3, 6, 7] = [[[4], [1, 5], [0, 2], [3], [6], [7]],
      [[4], [1, 5], [0], [2, 3], [6], [7]],
      [[4], [1], [5], [0, 2, 3], [6], [7]],
      [[4], [1, 5], [0], [2], [3, 6], [7]],
      [[4], [1], [5], [0, 2], [3, 6], [7]],
      [[4], [1], [5], [0], [2, 3, 6], [7]],
      [[4], [1], [5], [0, 2, 3], [6, 7]],
      [[4], [1, 5], [0, 2], [3, 6, 7]],
      [[4], [1, 5], [0], [2, 3, 6, 7]],
      [[4], [1], [5], [0, 2, 3, 6, 7]],
      [[4], [1, 5], [0, 2, 3, 6, 7]]]) = true) := by decide +kernel

theorem checked350 : fastSearch 7 9 [4, 5, 1, 2, 0, 7, 6, 3] = out350 :=
  of_decide_eq_true checkedBatch350.1

theorem checked351 : fastSearch 7 9 [4, 5, 1, 0, 7, 6, 3, 2] = out351 :=
  of_decide_eq_true checkedBatch350.2.1

theorem checked352 : fastSearch 7 9 [4, 1, 5, 7, 6, 3, 2, 0] = out352 :=
  of_decide_eq_true checkedBatch350.2.2.1

theorem checked353 : fastSearch 7 9 [4, 5, 1, 7, 6, 3, 2, 0] = out353 :=
  of_decide_eq_true checkedBatch350.2.2.2.1

theorem next354 : fastNext 7 [4, 1, 5, 0, 2, 3, 6, 7] = [[[4], [1, 5], [0, 2], [3], [6], [7]], [[4], [1, 5], [0], [2, 3], [6], [7]], [[4], [1], [5], [0, 2, 3], [6], [7]], [[4], [1, 5], [0], [2], [3, 6], [7]], [[4], [1], [5], [0, 2], [3, 6], [7]], [[4], [1], [5], [0], [2, 3, 6], [7]], [[4], [1], [5], [0, 2, 3], [6, 7]], [[4], [1, 5], [0, 2], [3, 6, 7]], [[4], [1, 5], [0], [2, 3, 6, 7]], [[4], [1], [5], [0, 2, 3, 6, 7]], [[4], [1, 5], [0, 2, 3, 6, 7]]] :=
  of_decide_eq_true checkedBatch350.2.2.2.2

def out355 : List Schedule := []

def out356 : List Schedule := []

def out357 : List Schedule := []

def out358 : List Schedule := []

def out359 : List Schedule := []

private theorem checkedBatch355 :
    (decide (fastSearch 7 10 [4, 1, 0, 5, 3, 2, 6, 7] = out355) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 5, 0, 3, 2, 6, 7] = out356) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 0, 5, 2, 6, 3, 7] = out357) = true) ∧
    (decide (fastSearch 7 9 [5, 4, 1, 0, 2, 6, 3, 7] = out358) = true) ∧
    (decide (fastSearch 7 9 [1, 5, 4, 2, 0, 6, 3, 7] = out359) = true) := by decide +kernel

theorem checked355 : fastSearch 7 10 [4, 1, 0, 5, 3, 2, 6, 7] = out355 :=
  of_decide_eq_true checkedBatch355.1

theorem checked356 : fastSearch 7 10 [1, 4, 5, 0, 3, 2, 6, 7] = out356 :=
  of_decide_eq_true checkedBatch355.2.1

theorem checked357 : fastSearch 7 10 [4, 1, 0, 5, 2, 6, 3, 7] = out357 :=
  of_decide_eq_true checkedBatch355.2.2.1

theorem checked358 : fastSearch 7 9 [5, 4, 1, 0, 2, 6, 3, 7] = out358 :=
  of_decide_eq_true checkedBatch355.2.2.2.1

theorem checked359 : fastSearch 7 9 [1, 5, 4, 2, 0, 6, 3, 7] = out359 :=
  of_decide_eq_true checkedBatch355.2.2.2.2

end MarkedDeterminantCoverage7
