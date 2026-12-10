/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction17
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction17.next340
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out341 : List Schedule := []

def out342 : List Schedule := []

def out344 : List Schedule := []

private theorem checkedBatch340 :
    (decide (fastNext 2 [2, 1, 4, 6, 0, 3, 7, 5] = [[[2], [1, 4, 6], [0], [3], [7], [5]],
      [[2], [1, 4], [6], [0, 3], [7], [5]],
      [[2], [1], [4, 6], [0, 3], [7], [5]],
      [[2], [1, 4], [6], [0], [3, 7], [5]],
      [[2], [1], [4, 6], [0], [3, 7], [5]],
      [[2], [1], [4], [6], [0, 3, 7], [5]],
      [[2], [1, 4, 6], [0, 3, 7], [5]]]) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 4, 0, 6, 7, 5, 3] = out341) = true) ∧
    (decide (fastSearch 2 11 [2, 4, 1, 6, 0, 7, 5, 3] = out342) = true) ∧
    (decide (fastNext 2 [2, 1, 4, 0, 6, 3, 5, 7] = [[[2], [1, 4], [0, 6], [3], [5], [7]],
      [[2], [1, 4], [0], [6], [3, 5], [7]],
      [[2], [1], [4], [0, 6], [3, 5], [7]],
      [[2], [1, 4], [0], [6], [3], [5, 7]],
      [[2], [1], [4], [0, 6], [3], [5, 7]],
      [[2], [1], [4], [0], [6], [3, 5, 7]],
      [[2], [1, 4], [0, 6], [3, 5, 7]]]) = true) ∧
    (decide (fastSearch 2 11 [2, 4, 1, 3, 0, 6, 7, 5] = out344) = true) := by decide +kernel

theorem next340 : fastNext 2 [2, 1, 4, 6, 0, 3, 7, 5] = [[[2], [1, 4, 6], [0], [3], [7], [5]], [[2], [1, 4], [6], [0, 3], [7], [5]], [[2], [1], [4, 6], [0, 3], [7], [5]], [[2], [1, 4], [6], [0], [3, 7], [5]], [[2], [1], [4, 6], [0], [3, 7], [5]], [[2], [1], [4], [6], [0, 3, 7], [5]], [[2], [1, 4, 6], [0, 3, 7], [5]]] :=
  of_decide_eq_true checkedBatch340.1

theorem checked341 : fastSearch 2 11 [2, 1, 4, 0, 6, 7, 5, 3] = out341 :=
  of_decide_eq_true checkedBatch340.2.1

theorem checked342 : fastSearch 2 11 [2, 4, 1, 6, 0, 7, 5, 3] = out342 :=
  of_decide_eq_true checkedBatch340.2.2.1

theorem next343 : fastNext 2 [2, 1, 4, 0, 6, 3, 5, 7] = [[[2], [1, 4], [0, 6], [3], [5], [7]], [[2], [1, 4], [0], [6], [3, 5], [7]], [[2], [1], [4], [0, 6], [3, 5], [7]], [[2], [1, 4], [0], [6], [3], [5, 7]], [[2], [1], [4], [0, 6], [3], [5, 7]], [[2], [1], [4], [0], [6], [3, 5, 7]], [[2], [1, 4], [0, 6], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch340.2.2.2.1

theorem checked344 : fastSearch 2 11 [2, 4, 1, 3, 0, 6, 7, 5] = out344 :=
  of_decide_eq_true checkedBatch340.2.2.2.2

def out345 : List Schedule := []

def out346 : List Schedule := []

def out347 : List Schedule := []

def out348 : List Schedule := []

private theorem checkedBatch345 :
    (decide (fastSearch 2 11 [2, 1, 4, 6, 3, 0, 7, 5] = out345) = true) ∧
    (decide (fastSearch 2 11 [2, 4, 1, 0, 3, 7, 6, 5] = out346) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 4, 3, 0, 7, 6, 5] = out347) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 4, 0, 7, 6, 3, 5] = out348) = true) ∧
    (decide (fastNext 2 [2, 1, 4, 0, 3, 6, 7, 5] = [[[2], [1, 4], [0, 3], [6], [7], [5]],
      [[2], [1, 4], [0], [3, 6], [7], [5]],
      [[2], [1], [4], [0, 3, 6], [7], [5]],
      [[2], [1, 4], [0], [3], [6, 7], [5]],
      [[2], [1], [4], [0, 3], [6, 7], [5]],
      [[2], [1], [4], [0], [3, 6, 7], [5]]]) = true) := by decide +kernel

theorem checked345 : fastSearch 2 11 [2, 1, 4, 6, 3, 0, 7, 5] = out345 :=
  of_decide_eq_true checkedBatch345.1

theorem checked346 : fastSearch 2 11 [2, 4, 1, 0, 3, 7, 6, 5] = out346 :=
  of_decide_eq_true checkedBatch345.2.1

theorem checked347 : fastSearch 2 11 [2, 1, 4, 3, 0, 7, 6, 5] = out347 :=
  of_decide_eq_true checkedBatch345.2.2.1

theorem checked348 : fastSearch 2 11 [2, 1, 4, 0, 7, 6, 3, 5] = out348 :=
  of_decide_eq_true checkedBatch345.2.2.2.1

theorem next349 : fastNext 2 [2, 1, 4, 0, 3, 6, 7, 5] = [[[2], [1, 4], [0, 3], [6], [7], [5]], [[2], [1, 4], [0], [3, 6], [7], [5]], [[2], [1], [4], [0, 3, 6], [7], [5]], [[2], [1, 4], [0], [3], [6, 7], [5]], [[2], [1], [4], [0, 3], [6, 7], [5]], [[2], [1], [4], [0], [3, 6, 7], [5]]] :=
  of_decide_eq_true checkedBatch345.2.2.2.2

def out351 : List Schedule := []

def out352 : List Schedule := [[[[0, 4], [3], [2], [1, 6], [5], [7]], [[4], [0], [3], [2, 6], [1, 5, 7]], [[4], [0, 3, 6], [2, 7], [5], [1]], [[4, 6], [3], [0, 7], [2], [5], [1]], [[6], [4], [3], [7], [0, 2, 5], [1]], [[6], [4], [3, 7], [5], [2], [0, 1]], [[6], [4, 7], [3, 5], [2], [1], [0]], [[6, 7], [4, 5], [3], [2], [1], [0]]]]

def out353 : List Schedule := []

def out354 : List Schedule := []

private theorem checkedBatch350 :
    (decide (fastNext 2 [2, 1, 0, 4, 3, 6, 5, 7] = [[[2], [1], [0, 4], [3, 6], [5], [7]],
      [[2], [1], [0, 4], [3], [6], [5, 7]],
      [[2], [1], [0], [4], [3, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 2 13 [1, 0, 4, 3, 2, 6, 5, 7] = out351) = true) ∧
    (decide (fastSearch 2 13 [0, 4, 3, 2, 1, 6, 5, 7] = out352) = true) ∧
    (decide (fastSearch 2 13 [4, 3, 2, 1, 0, 6, 5, 7] = out353) = true) ∧
    (decide (fastSearch 2 10 [6, 1, 2, 3, 0, 5, 4, 7] = out354) = true) := by decide +kernel

theorem next350 : fastNext 2 [2, 1, 0, 4, 3, 6, 5, 7] = [[[2], [1], [0, 4], [3, 6], [5], [7]], [[2], [1], [0, 4], [3], [6], [5, 7]], [[2], [1], [0], [4], [3, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch350.1

theorem checked351 : fastSearch 2 13 [1, 0, 4, 3, 2, 6, 5, 7] = out351 :=
  of_decide_eq_true checkedBatch350.2.1

theorem checked352 : fastSearch 2 13 [0, 4, 3, 2, 1, 6, 5, 7] = out352 :=
  of_decide_eq_true checkedBatch350.2.2.1

theorem checked353 : fastSearch 2 13 [4, 3, 2, 1, 0, 6, 5, 7] = out353 :=
  of_decide_eq_true checkedBatch350.2.2.2.1

theorem checked354 : fastSearch 2 10 [6, 1, 2, 3, 0, 5, 4, 7] = out354 :=
  of_decide_eq_true checkedBatch350.2.2.2.2

def out355 : List Schedule := []

def out356 : List Schedule := []

def out357 : List Schedule := []

def out358 : List Schedule := []

def out359 : List Schedule := []

private theorem checkedBatch355 :
    (decide (fastSearch 2 10 [6, 1, 2, 0, 5, 3, 4, 7] = out355) = true) ∧
    (decide (fastSearch 2 10 [1, 6, 2, 5, 3, 0, 4, 7] = out356) = true) ∧
    (decide (fastSearch 2 10 [6, 1, 2, 0, 3, 5, 7, 4] = out357) = true) ∧
    (decide (fastSearch 2 10 [1, 6, 2, 3, 0, 5, 7, 4] = out358) = true) ∧
    (decide (fastSearch 2 10 [1, 6, 2, 0, 5, 3, 7, 4] = out359) = true) := by decide +kernel

theorem checked355 : fastSearch 2 10 [6, 1, 2, 0, 5, 3, 4, 7] = out355 :=
  of_decide_eq_true checkedBatch355.1

theorem checked356 : fastSearch 2 10 [1, 6, 2, 5, 3, 0, 4, 7] = out356 :=
  of_decide_eq_true checkedBatch355.2.1

theorem checked357 : fastSearch 2 10 [6, 1, 2, 0, 3, 5, 7, 4] = out357 :=
  of_decide_eq_true checkedBatch355.2.2.1

theorem checked358 : fastSearch 2 10 [1, 6, 2, 3, 0, 5, 7, 4] = out358 :=
  of_decide_eq_true checkedBatch355.2.2.2.1

theorem checked359 : fastSearch 2 10 [1, 6, 2, 0, 5, 3, 7, 4] = out359 :=
  of_decide_eq_true checkedBatch355.2.2.2.2

end MarkedDeterminantCoverage2
