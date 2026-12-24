/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction17
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction17.checked340
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out340 : List Schedule := []

def out342 : List Schedule := []

def out343 : List Schedule := []

def out344 : List Schedule := []

private theorem checkedBatch340 :
    (decide (fastSearch 1 11 [6, 4, 2, 1, 0, 7, 3, 5] = out340) = true) ∧
    (decide (fastNext 1 [0, 1, 2, 4, 6, 3, 7, 5] = [[[0, 1, 2], [4], [6], [3], [7], [5]],
      [[0], [1], [2, 4, 6], [3], [7], [5]],
      [[0, 1], [2, 4, 6], [3], [7], [5]],
      [[0, 1, 2, 4, 6], [3], [7], [5]],
      [[0], [1], [2, 4], [6], [3, 7], [5]],
      [[0, 1, 2, 4], [6], [3, 7], [5]],
      [[0], [1], [2], [4, 6], [3, 7], [5]],
      [[0, 1, 2], [4, 6], [3, 7], [5]],
      [[0], [1, 2, 4, 6], [3, 7], [5]],
      [[0, 1, 2, 4, 6], [3, 7], [5]]]) = true) ∧
    (decide (fastSearch 1 12 [2, 1, 0, 4, 6, 3, 7, 5] = out342) = true) ∧
    (decide (fastSearch 1 10 [1, 4, 6, 0, 3, 2, 7, 5] = out343) = true) ∧
    (decide (fastSearch 1 9 [1, 6, 4, 2, 0, 7, 3, 5] = out344) = true) := by decide +kernel

theorem checked340 : fastSearch 1 11 [6, 4, 2, 1, 0, 7, 3, 5] = out340 :=
  of_decide_eq_true checkedBatch340.1

theorem next341 : fastNext 1 [0, 1, 2, 4, 6, 3, 7, 5] = [[[0, 1, 2], [4], [6], [3], [7], [5]], [[0], [1], [2, 4, 6], [3], [7], [5]], [[0, 1], [2, 4, 6], [3], [7], [5]], [[0, 1, 2, 4, 6], [3], [7], [5]], [[0], [1], [2, 4], [6], [3, 7], [5]], [[0, 1, 2, 4], [6], [3, 7], [5]], [[0], [1], [2], [4, 6], [3, 7], [5]], [[0, 1, 2], [4, 6], [3, 7], [5]], [[0], [1, 2, 4, 6], [3, 7], [5]], [[0, 1, 2, 4, 6], [3, 7], [5]]] :=
  of_decide_eq_true checkedBatch340.2.1

theorem checked342 : fastSearch 1 12 [2, 1, 0, 4, 6, 3, 7, 5] = out342 :=
  of_decide_eq_true checkedBatch340.2.2.1

theorem checked343 : fastSearch 1 10 [1, 4, 6, 0, 3, 2, 7, 5] = out343 :=
  of_decide_eq_true checkedBatch340.2.2.2.1

theorem checked344 : fastSearch 1 9 [1, 6, 4, 2, 0, 7, 3, 5] = out344 :=
  of_decide_eq_true checkedBatch340.2.2.2.2

def out345 : List Schedule := []

def out346 : List Schedule := []

def out347 : List Schedule := []

def out348 : List Schedule := []

def out349 : List Schedule := []

private theorem checkedBatch345 :
    (decide (fastSearch 1 9 [1, 6, 4, 0, 7, 2, 3, 5] = out345) = true) ∧
    (decide (fastSearch 1 9 [1, 4, 6, 7, 2, 0, 3, 5] = out346) = true) ∧
    (decide (fastSearch 1 9 [4, 1, 6, 7, 2, 0, 3, 5] = out347) = true) ∧
    (decide (fastSearch 1 9 [6, 4, 1, 7, 2, 0, 3, 5] = out348) = true) ∧
    (decide (fastSearch 1 9 [1, 6, 4, 0, 2, 7, 5, 3] = out349) = true) := by decide +kernel

theorem checked345 : fastSearch 1 9 [1, 6, 4, 0, 7, 2, 3, 5] = out345 :=
  of_decide_eq_true checkedBatch345.1

theorem checked346 : fastSearch 1 9 [1, 4, 6, 7, 2, 0, 3, 5] = out346 :=
  of_decide_eq_true checkedBatch345.2.1

theorem checked347 : fastSearch 1 9 [4, 1, 6, 7, 2, 0, 3, 5] = out347 :=
  of_decide_eq_true checkedBatch345.2.2.1

theorem checked348 : fastSearch 1 9 [6, 4, 1, 7, 2, 0, 3, 5] = out348 :=
  of_decide_eq_true checkedBatch345.2.2.2.1

theorem checked349 : fastSearch 1 9 [1, 6, 4, 0, 2, 7, 5, 3] = out349 :=
  of_decide_eq_true checkedBatch345.2.2.2.2

def out350 : List Schedule := []

def out351 : List Schedule := []

def out352 : List Schedule := []

def out353 : List Schedule := []

def out354 : List Schedule := []

private theorem checkedBatch350 :
    (decide (fastSearch 1 9 [1, 4, 6, 2, 0, 7, 5, 3] = out350) = true) ∧
    (decide (fastSearch 1 9 [6, 4, 1, 2, 0, 7, 5, 3] = out351) = true) ∧
    (decide (fastSearch 1 9 [1, 4, 6, 0, 7, 2, 5, 3] = out352) = true) ∧
    (decide (fastSearch 1 9 [6, 4, 1, 0, 7, 2, 5, 3] = out353) = true) ∧
    (decide (fastSearch 1 9 [1, 6, 4, 7, 2, 0, 5, 3] = out354) = true) := by decide +kernel

theorem checked350 : fastSearch 1 9 [1, 4, 6, 2, 0, 7, 5, 3] = out350 :=
  of_decide_eq_true checkedBatch350.1

theorem checked351 : fastSearch 1 9 [6, 4, 1, 2, 0, 7, 5, 3] = out351 :=
  of_decide_eq_true checkedBatch350.2.1

theorem checked352 : fastSearch 1 9 [1, 4, 6, 0, 7, 2, 5, 3] = out352 :=
  of_decide_eq_true checkedBatch350.2.2.1

theorem checked353 : fastSearch 1 9 [6, 4, 1, 0, 7, 2, 5, 3] = out353 :=
  of_decide_eq_true checkedBatch350.2.2.2.1

theorem checked354 : fastSearch 1 9 [1, 6, 4, 7, 2, 0, 5, 3] = out354 :=
  of_decide_eq_true checkedBatch350.2.2.2.2

def out355 : List Schedule := []

def out357 : List Schedule := []

def out359 : List Schedule := []

private theorem checkedBatch355 :
    (decide (fastSearch 1 9 [6, 4, 1, 7, 2, 0, 5, 3] = out355) = true) ∧
    (decide (fastNext 1 [1, 4, 6, 0, 2, 7, 3, 5] = [[[1], [4, 6], [0, 2], [7], [3], [5]],
      [[1], [4, 6], [0], [2, 7], [3], [5]],
      [[1], [4], [6], [0, 2, 7], [3], [5]],
      [[1, 4], [6], [0, 2, 7], [3], [5]],
      [[1, 4, 6], [0, 2, 7], [3], [5]],
      [[1], [4, 6], [0], [2], [7], [3, 5]],
      [[1], [4], [6], [0, 2], [7], [3, 5]],
      [[1, 4, 6], [0, 2], [7], [3, 5]],
      [[1], [4], [6], [0], [2, 7], [3, 5]],
      [[1, 4, 6], [0], [2, 7], [3, 5]],
      [[1], [4, 6], [0, 2, 7], [3, 5]],
      [[1, 4, 6], [0, 2, 7], [3, 5]]]) = true) ∧
    (decide (fastSearch 1 10 [1, 4, 0, 6, 7, 3, 2, 5] = out357) = true) ∧
    (decide (fastNext 1 [1, 4, 0, 6, 2, 3, 7, 5] = [[[1], [4], [0, 6], [2, 3], [7], [5]],
      [[1], [4], [0, 6], [2], [3, 7], [5]],
      [[1], [4], [0], [6], [2, 3, 7], [5]],
      [[1, 4], [0], [6], [2, 3, 7], [5]]]) = true) ∧
    (decide (fastSearch 1 10 [1, 4, 6, 2, 0, 7, 3, 5] = out359) = true) := by decide +kernel

theorem checked355 : fastSearch 1 9 [6, 4, 1, 7, 2, 0, 5, 3] = out355 :=
  of_decide_eq_true checkedBatch355.1

theorem next356 : fastNext 1 [1, 4, 6, 0, 2, 7, 3, 5] = [[[1], [4, 6], [0, 2], [7], [3], [5]], [[1], [4, 6], [0], [2, 7], [3], [5]], [[1], [4], [6], [0, 2, 7], [3], [5]], [[1, 4], [6], [0, 2, 7], [3], [5]], [[1, 4, 6], [0, 2, 7], [3], [5]], [[1], [4, 6], [0], [2], [7], [3, 5]], [[1], [4], [6], [0, 2], [7], [3, 5]], [[1, 4, 6], [0, 2], [7], [3, 5]], [[1], [4], [6], [0], [2, 7], [3, 5]], [[1, 4, 6], [0], [2, 7], [3, 5]], [[1], [4, 6], [0, 2, 7], [3, 5]], [[1, 4, 6], [0, 2, 7], [3, 5]]] :=
  of_decide_eq_true checkedBatch355.2.1

theorem checked357 : fastSearch 1 10 [1, 4, 0, 6, 7, 3, 2, 5] = out357 :=
  of_decide_eq_true checkedBatch355.2.2.1

theorem next358 : fastNext 1 [1, 4, 0, 6, 2, 3, 7, 5] = [[[1], [4], [0, 6], [2, 3], [7], [5]], [[1], [4], [0, 6], [2], [3, 7], [5]], [[1], [4], [0], [6], [2, 3, 7], [5]], [[1, 4], [0], [6], [2, 3, 7], [5]]] :=
  of_decide_eq_true checkedBatch355.2.2.2.1

theorem checked359 : fastSearch 1 10 [1, 4, 6, 2, 0, 7, 3, 5] = out359 :=
  of_decide_eq_true checkedBatch355.2.2.2.2

end MarkedDeterminantCoverage1
