/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction17
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction17.next340
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out341 : List Schedule := []

def out342 : List Schedule := []

def out343 : List Schedule := []

def out344 : List Schedule := []

private theorem checkedBatch340 :
    (decide (fastNext 6 [1, 2, 0, 5, 3, 4, 6, 7] = [[[1, 2], [0, 5], [3], [4], [6], [7]],
      [[1, 2], [0], [5], [3, 4], [6], [7]],
      [[1], [2], [0, 5], [3, 4], [6], [7]],
      [[1, 2], [0, 5], [3, 4, 6], [7]],
      [[1, 2], [0, 5], [3, 4], [6, 7]],
      [[1], [2], [0], [5], [3], [4, 6, 7]],
      [[1, 2], [0, 5], [3], [4, 6, 7]],
      [[1, 2], [0], [5], [3, 4, 6, 7]],
      [[1], [2], [0, 5], [3, 4, 6, 7]],
      [[1, 2], [0, 5], [3, 4, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 12 [1, 0, 5, 3, 2, 4, 6, 7] = out341) = true) ∧
    (decide (fastSearch 6 12 [1, 3, 2, 0, 5, 6, 4, 7] = out342) = true) ∧
    (decide (fastSearch 6 12 [1, 0, 5, 3, 2, 6, 4, 7] = out343) = true) ∧
    (decide (fastSearch 6 12 [1, 5, 3, 2, 0, 6, 4, 7] = out344) = true) := by decide +kernel

theorem next340 : fastNext 6 [1, 2, 0, 5, 3, 4, 6, 7] = [[[1, 2], [0, 5], [3], [4], [6], [7]], [[1, 2], [0], [5], [3, 4], [6], [7]], [[1], [2], [0, 5], [3, 4], [6], [7]], [[1, 2], [0, 5], [3, 4, 6], [7]], [[1, 2], [0, 5], [3, 4], [6, 7]], [[1], [2], [0], [5], [3], [4, 6, 7]], [[1, 2], [0, 5], [3], [4, 6, 7]], [[1, 2], [0], [5], [3, 4, 6, 7]], [[1], [2], [0, 5], [3, 4, 6, 7]], [[1, 2], [0, 5], [3, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch340.1

theorem checked341 : fastSearch 6 12 [1, 0, 5, 3, 2, 4, 6, 7] = out341 :=
  of_decide_eq_true checkedBatch340.2.1

theorem checked342 : fastSearch 6 12 [1, 3, 2, 0, 5, 6, 4, 7] = out342 :=
  of_decide_eq_true checkedBatch340.2.2.1

theorem checked343 : fastSearch 6 12 [1, 0, 5, 3, 2, 6, 4, 7] = out343 :=
  of_decide_eq_true checkedBatch340.2.2.2.1

theorem checked344 : fastSearch 6 12 [1, 5, 3, 2, 0, 6, 4, 7] = out344 :=
  of_decide_eq_true checkedBatch340.2.2.2.2

def out345 : List Schedule := []

def out346 : List Schedule := []

def out347 : List Schedule := []

def out348 : List Schedule := []

def out349 : List Schedule := []

private theorem checkedBatch345 :
    (decide (fastSearch 6 11 [3, 1, 2, 5, 0, 4, 7, 6] = out345) = true) ∧
    (decide (fastSearch 6 11 [3, 1, 2, 0, 5, 7, 4, 6] = out346) = true) ∧
    (decide (fastSearch 6 10 [3, 1, 2, 5, 7, 0, 4, 6] = out347) = true) ∧
    (decide (fastSearch 6 10 [1, 3, 5, 2, 7, 0, 4, 6] = out348) = true) ∧
    (decide (fastSearch 6 10 [3, 1, 5, 2, 7, 0, 6, 4] = out349) = true) := by decide +kernel

theorem checked345 : fastSearch 6 11 [3, 1, 2, 5, 0, 4, 7, 6] = out345 :=
  of_decide_eq_true checkedBatch345.1

theorem checked346 : fastSearch 6 11 [3, 1, 2, 0, 5, 7, 4, 6] = out346 :=
  of_decide_eq_true checkedBatch345.2.1

theorem checked347 : fastSearch 6 10 [3, 1, 2, 5, 7, 0, 4, 6] = out347 :=
  of_decide_eq_true checkedBatch345.2.2.1

theorem checked348 : fastSearch 6 10 [1, 3, 5, 2, 7, 0, 4, 6] = out348 :=
  of_decide_eq_true checkedBatch345.2.2.2.1

theorem checked349 : fastSearch 6 10 [3, 1, 5, 2, 7, 0, 6, 4] = out349 :=
  of_decide_eq_true checkedBatch345.2.2.2.2

def out352 : List Schedule := []

def out353 : List Schedule := []

def out354 : List Schedule := []

private theorem checkedBatch350 :
    (decide (fastNext 6 [1, 3, 2, 5, 0, 7, 4, 6] = [[[1, 3], [2, 5], [0], [7], [4], [6]],
      [[1, 3], [2], [5], [0, 7], [4], [6]],
      [[1], [3], [2, 5], [0, 7], [4], [6]],
      [[1, 3], [2, 5], [0, 7], [4, 6]]]) = true) ∧
    (decide (fastNext 6 [1, 3, 2, 0, 5, 4, 7, 6] = [[[1, 3], [2], [0, 5], [4], [7], [6]],
      [[1, 3], [2], [0], [5], [4, 7], [6]],
      [[1], [3], [2], [0, 5], [4, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 11 [1, 5, 0, 3, 4, 2, 7, 6] = out352) = true) ∧
    (decide (fastSearch 6 10 [5, 1, 3, 0, 2, 7, 4, 6] = out353) = true) ∧
    (decide (fastSearch 6 10 [5, 1, 0, 3, 7, 2, 4, 6] = out354) = true) := by decide +kernel

theorem next350 : fastNext 6 [1, 3, 2, 5, 0, 7, 4, 6] = [[[1, 3], [2, 5], [0], [7], [4], [6]], [[1, 3], [2], [5], [0, 7], [4], [6]], [[1], [3], [2, 5], [0, 7], [4], [6]], [[1, 3], [2, 5], [0, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch350.1

theorem next351 : fastNext 6 [1, 3, 2, 0, 5, 4, 7, 6] = [[[1, 3], [2], [0, 5], [4], [7], [6]], [[1, 3], [2], [0], [5], [4, 7], [6]], [[1], [3], [2], [0, 5], [4, 7], [6]]] :=
  of_decide_eq_true checkedBatch350.2.1

theorem checked352 : fastSearch 6 11 [1, 5, 0, 3, 4, 2, 7, 6] = out352 :=
  of_decide_eq_true checkedBatch350.2.2.1

theorem checked353 : fastSearch 6 10 [5, 1, 3, 0, 2, 7, 4, 6] = out353 :=
  of_decide_eq_true checkedBatch350.2.2.2.1

theorem checked354 : fastSearch 6 10 [5, 1, 0, 3, 7, 2, 4, 6] = out354 :=
  of_decide_eq_true checkedBatch350.2.2.2.2

def out355 : List Schedule := []

def out356 : List Schedule := []

def out358 : List Schedule := []

private theorem checkedBatch355 :
    (decide (fastSearch 6 10 [1, 5, 3, 0, 7, 2, 4, 6] = out355) = true) ∧
    (decide (fastSearch 6 10 [5, 1, 3, 0, 7, 2, 6, 4] = out356) = true) ∧
    (decide (fastNext 6 [1, 5, 0, 3, 2, 7, 4, 6] = [[[1, 5], [0, 3], [2], [7], [4], [6]],
      [[1, 5], [0], [3], [2, 7], [4], [6]],
      [[1], [5], [0, 3], [2, 7], [4], [6]],
      [[1, 5], [0, 3], [2, 7], [4, 6]]]) = true) ∧
    (decide (fastSearch 6 11 [1, 0, 5, 3, 7, 4, 2, 6] = out358) = true) ∧
    (decide (fastNext 6 [1, 0, 5, 3, 2, 4, 7, 6] = [[[1], [0, 5], [3], [2, 4], [7], [6]],
      [[1], [0, 5], [3], [2], [4, 7], [6]],
      [[1], [0], [5], [3], [2, 4, 7], [6]]]) = true) := by decide +kernel

theorem checked355 : fastSearch 6 10 [1, 5, 3, 0, 7, 2, 4, 6] = out355 :=
  of_decide_eq_true checkedBatch355.1

theorem checked356 : fastSearch 6 10 [5, 1, 3, 0, 7, 2, 6, 4] = out356 :=
  of_decide_eq_true checkedBatch355.2.1

theorem next357 : fastNext 6 [1, 5, 0, 3, 2, 7, 4, 6] = [[[1, 5], [0, 3], [2], [7], [4], [6]], [[1, 5], [0], [3], [2, 7], [4], [6]], [[1], [5], [0, 3], [2, 7], [4], [6]], [[1, 5], [0, 3], [2, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch355.2.2.1

theorem checked358 : fastSearch 6 11 [1, 0, 5, 3, 7, 4, 2, 6] = out358 :=
  of_decide_eq_true checkedBatch355.2.2.2.1

theorem next359 : fastNext 6 [1, 0, 5, 3, 2, 4, 7, 6] = [[[1], [0, 5], [3], [2, 4], [7], [6]], [[1], [0, 5], [3], [2], [4, 7], [6]], [[1], [0], [5], [3], [2, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch355.2.2.2.2

end MarkedDeterminantCoverage6
