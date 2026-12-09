/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction17
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction17.checked340
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out340 : List Schedule := []

def out341 : List Schedule := [[[[5], [1], [0, 6], [4], [2], [3, 7]], [[5], [1, 6], [0], [4], [2, 7], [3]], [[5], [6], [1], [0, 4, 7], [2], [3]], [[5, 6], [1, 7], [4], [0], [2], [3]], [[6], [5], [7], [1, 4], [0, 2, 3]], [[6], [5, 7], [4], [1, 3], [2], [0]], [[6, 7], [5], [4], [3], [1, 2], [0]]]]

def out342 : List Schedule := []

def out343 : List Schedule := [[[[0, 6], [5], [1], [4], [2], [3, 7]], [[6], [0, 5], [1], [4], [2, 7], [3]], [[6], [5], [0, 1, 4, 7], [2, 3]], [[6], [5, 7], [4], [1], [0, 3], [2]], [[6], [7], [5], [4], [1, 3], [0, 2]], [[6, 7], [5], [4], [3], [1, 2], [0]]], [[[0], [6], [5], [1, 4], [2, 3, 7]], [[0, 6], [5], [4], [1, 7], [3], [2]], [[6], [0, 5], [4], [7], [1, 3], [2]], [[6], [5], [0, 4, 7], [3], [1], [2]], [[6], [5], [7], [4], [0, 3], [1, 2]], [[6], [5, 7], [4], [3], [0, 2], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]]]

def out344 : List Schedule := [[[[0], [5], [1, 6], [4], [3], [2, 7]], [[0, 5, 6], [1, 4], [3], [7], [2]], [[6], [5], [0], [4], [1, 3, 7], [2]], [[6], [5], [0, 4, 7], [3], [1], [2]], [[6], [5], [7], [4], [0, 3], [1, 2]], [[6], [5, 7], [4], [3], [0, 2], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]]]

private theorem checkedBatch340 :
    (decide (fastSearch 4 11 [5, 1, 0, 2, 6, 4, 3, 7] = out340) = true) ∧
    (decide (fastSearch 4 10 [5, 1, 0, 6, 4, 2, 3, 7] = out341) = true) ∧
    (decide (fastSearch 4 10 [1, 0, 6, 5, 4, 2, 3, 7] = out342) = true) ∧
    (decide (fastSearch 4 10 [0, 6, 5, 1, 4, 2, 3, 7] = out343) = true) ∧
    (decide (fastSearch 4 10 [0, 5, 1, 6, 4, 3, 2, 7] = out344) = true) := by decide +kernel

theorem checked340 : fastSearch 4 11 [5, 1, 0, 2, 6, 4, 3, 7] = out340 :=
  of_decide_eq_true checkedBatch340.1

theorem checked341 : fastSearch 4 10 [5, 1, 0, 6, 4, 2, 3, 7] = out341 :=
  of_decide_eq_true checkedBatch340.2.1

theorem checked342 : fastSearch 4 10 [1, 0, 6, 5, 4, 2, 3, 7] = out342 :=
  of_decide_eq_true checkedBatch340.2.2.1

theorem checked343 : fastSearch 4 10 [0, 6, 5, 1, 4, 2, 3, 7] = out343 :=
  of_decide_eq_true checkedBatch340.2.2.2.1

theorem checked344 : fastSearch 4 10 [0, 5, 1, 6, 4, 3, 2, 7] = out344 :=
  of_decide_eq_true checkedBatch340.2.2.2.2

def out345 : List Schedule := []

def out346 : List Schedule := [[[[5], [0, 6], [1], [4], [2, 7], [3]], [[5, 6], [0, 1, 4, 7], [2], [3]], [[6], [5, 7], [4], [1], [0, 2], [3]], [[6, 7], [5], [4], [1], [2], [0, 3]], [[7], [6], [5], [4], [1, 2, 3], [0]]], [[[5], [0, 6], [1], [4], [2, 7], [3]], [[5, 6], [0, 1, 4, 7], [2], [3]], [[6], [5], [7], [4], [1], [0, 2, 3]], [[6], [5, 7], [4], [1, 3], [2], [0]], [[6, 7], [5], [4], [3], [1, 2], [0]]], [[[5], [0, 6], [1], [4], [2, 7], [3]], [[5, 6], [0, 1, 4, 7], [2, 3]], [[6], [5, 7], [4], [1], [0, 3], [2]], [[6], [7], [5], [4], [1, 3], [0, 2]], [[6, 7], [5], [4], [3], [1, 2], [0]]]]

def out347 : List Schedule := [[[[5], [0, 1, 6], [4], [7], [2], [3]], [[5], [6], [1], [0, 4, 7], [2], [3]], [[5, 6], [1, 7], [4], [0], [2], [3]], [[6], [5], [7], [1, 4], [0, 2, 3]], [[6], [5, 7], [4], [1, 3], [2], [0]], [[6, 7], [5], [4], [3], [1, 2], [0]]]]

def out348 : List Schedule := [[[[0, 5, 6], [1], [4], [7], [2], [3]], [[6], [5], [0, 1, 4, 7], [2, 3]], [[6], [5, 7], [4], [1], [0, 3], [2]], [[6], [7], [5], [4], [1, 3], [0, 2]], [[6, 7], [5], [4], [3], [1, 2], [0]]], [[[0, 5, 6], [1, 4], [7], [2], [3]], [[6], [5], [0], [4], [1, 7], [2, 3]], [[6], [5], [0, 4, 7], [1], [3], [2]], [[6], [5, 7], [4], [0], [1, 3], [2]], [[6, 7], [5], [4], [0, 3], [1], [2]], [[7], [6], [5], [4], [3], [0, 1, 2]]], [[[0, 5, 6], [1, 4], [7], [2], [3]], [[6], [5], [0], [4], [1, 7], [2, 3]], [[6], [5], [0, 4, 7], [1], [3], [2]], [[6], [5], [7], [4], [0, 1, 3], [2]], [[6], [5, 7], [4], [3], [1], [0, 2]], [[6, 7], [5], [4], [3], [1, 2], [0]]]]

private theorem checkedBatch345 :
    (decide (fastSearch 4 10 [0, 1, 6, 5, 4, 3, 2, 7] = out345) = true) ∧
    (decide (fastSearch 4 9 [5, 0, 6, 1, 4, 2, 7, 3] = out346) = true) ∧
    (decide (fastSearch 4 9 [5, 0, 1, 6, 4, 7, 2, 3] = out347) = true) ∧
    (decide (fastSearch 4 9 [0, 5, 6, 1, 4, 7, 2, 3] = out348) = true) ∧
    (decide (fastNext 4 [0, 5, 1, 6, 4, 2, 7, 3] = [[[0, 5], [1, 6], [4], [2], [7], [3]],
      [[0, 5], [1], [6], [4], [2, 7], [3]],
      [[0], [5], [1, 6], [4], [2, 7], [3]]]) = true) := by decide +kernel

theorem checked345 : fastSearch 4 10 [0, 1, 6, 5, 4, 3, 2, 7] = out345 :=
  of_decide_eq_true checkedBatch345.1

theorem checked346 : fastSearch 4 9 [5, 0, 6, 1, 4, 2, 7, 3] = out346 :=
  of_decide_eq_true checkedBatch345.2.1

theorem checked347 : fastSearch 4 9 [5, 0, 1, 6, 4, 7, 2, 3] = out347 :=
  of_decide_eq_true checkedBatch345.2.2.1

theorem checked348 : fastSearch 4 9 [0, 5, 6, 1, 4, 7, 2, 3] = out348 :=
  of_decide_eq_true checkedBatch345.2.2.2.1

theorem next349 : fastNext 4 [0, 5, 1, 6, 4, 2, 7, 3] = [[[0, 5], [1, 6], [4], [2], [7], [3]], [[0, 5], [1], [6], [4], [2, 7], [3]], [[0], [5], [1, 6], [4], [2, 7], [3]]] :=
  of_decide_eq_true checkedBatch345.2.2.2.2

def out350 : List Schedule := []

def out351 : List Schedule := []

def out352 : List Schedule := []

def out353 : List Schedule := []

def out354 : List Schedule := []

private theorem checkedBatch350 :
    (decide (fastSearch 4 10 [0, 1, 6, 5, 4, 2, 7, 3] = out350) = true) ∧
    (decide (fastSearch 4 10 [0, 1, 5, 6, 4, 7, 3, 2] = out351) = true) ∧
    (decide (fastSearch 4 10 [5, 1, 0, 6, 4, 7, 3, 2] = out352) = true) ∧
    (decide (fastSearch 4 10 [1, 0, 6, 5, 4, 7, 3, 2] = out353) = true) ∧
    (decide (fastSearch 4 10 [0, 6, 5, 1, 4, 7, 3, 2] = out354) = true) := by decide +kernel

theorem checked350 : fastSearch 4 10 [0, 1, 6, 5, 4, 2, 7, 3] = out350 :=
  of_decide_eq_true checkedBatch350.1

theorem checked351 : fastSearch 4 10 [0, 1, 5, 6, 4, 7, 3, 2] = out351 :=
  of_decide_eq_true checkedBatch350.2.1

theorem checked352 : fastSearch 4 10 [5, 1, 0, 6, 4, 7, 3, 2] = out352 :=
  of_decide_eq_true checkedBatch350.2.2.1

theorem checked353 : fastSearch 4 10 [1, 0, 6, 5, 4, 7, 3, 2] = out353 :=
  of_decide_eq_true checkedBatch350.2.2.2.1

theorem checked354 : fastSearch 4 10 [0, 6, 5, 1, 4, 7, 3, 2] = out354 :=
  of_decide_eq_true checkedBatch350.2.2.2.2

def out355 : List Schedule := []

def out357 : List Schedule := [[[[5], [1], [0, 6], [4], [2], [3, 7]], [[5], [1, 6], [0], [4], [2, 7], [3]], [[5], [6], [1], [0, 4, 7], [2], [3]], [[5, 6], [1, 7], [4], [0], [2], [3]], [[6], [5], [7], [1, 4], [0, 2, 3]], [[6], [5, 7], [4], [1, 3], [2], [0]], [[6, 7], [5], [4], [3], [1, 2], [0]]]]

def out358 : List Schedule := []

def out359 : List Schedule := [[[[5], [0, 6], [4], [2], [1, 7], [3]], [[5, 6], [0], [4], [2, 7], [1], [3]], [[6], [5], [0, 4, 7], [2], [1], [3]], [[6], [5, 7], [4], [0, 2], [1], [3]], [[6], [7], [5], [4], [2], [0, 1, 3]], [[6, 7], [5], [4], [2, 3], [1], [0]]], [[[5], [0, 6], [4], [2], [1, 7], [3]], [[5, 6], [0], [4], [2, 7], [1], [3]], [[6], [5], [0, 4, 7], [2], [1], [3]], [[6], [5, 7], [4], [0], [2], [1, 3]], [[6], [7], [5], [4], [0, 2, 3], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]]]

private theorem checkedBatch355 :
    (decide (fastSearch 4 10 [6, 5, 1, 0, 4, 7, 3, 2] = out355) = true) ∧
    (decide (fastNext 4 [0, 1, 5, 6, 4, 2, 3, 7] = [[[0, 1, 5], [6], [4], [2], [3], [7]],
      [[0, 1], [5, 6], [4], [2], [3], [7]],
      [[0], [1, 5, 6], [4], [2], [3], [7]],
      [[0, 1], [5], [6], [4], [2, 3], [7]],
      [[0], [1, 5], [6], [4], [2, 3], [7]],
      [[0], [1], [5, 6], [4], [2, 3], [7]],
      [[0, 1], [5], [6], [4], [2], [3, 7]],
      [[0], [1, 5], [6], [4], [2], [3, 7]],
      [[0], [1], [5, 6], [4], [2], [3, 7]],
      [[0], [1], [5], [6], [4], [2, 3, 7]],
      [[0, 1, 5], [6], [4], [2, 3, 7]],
      [[0, 1], [5, 6], [4], [2, 3, 7]],
      [[0], [1, 5, 6], [4], [2, 3, 7]],
      [[0, 1, 5, 6], [4], [2, 3, 7]]]) = true) ∧
    (decide (fastSearch 4 11 [5, 1, 0, 6, 4, 2, 3, 7] = out357) = true) ∧
    (decide (fastSearch 4 10 [5, 0, 2, 1, 4, 6, 7, 3] = out358) = true) ∧
    (decide (fastSearch 4 10 [5, 0, 6, 4, 2, 1, 7, 3] = out359) = true) := by decide +kernel

theorem checked355 : fastSearch 4 10 [6, 5, 1, 0, 4, 7, 3, 2] = out355 :=
  of_decide_eq_true checkedBatch355.1

theorem next356 : fastNext 4 [0, 1, 5, 6, 4, 2, 3, 7] = [[[0, 1, 5], [6], [4], [2], [3], [7]], [[0, 1], [5, 6], [4], [2], [3], [7]], [[0], [1, 5, 6], [4], [2], [3], [7]], [[0, 1], [5], [6], [4], [2, 3], [7]], [[0], [1, 5], [6], [4], [2, 3], [7]], [[0], [1], [5, 6], [4], [2, 3], [7]], [[0, 1], [5], [6], [4], [2], [3, 7]], [[0], [1, 5], [6], [4], [2], [3, 7]], [[0], [1], [5, 6], [4], [2], [3, 7]], [[0], [1], [5], [6], [4], [2, 3, 7]], [[0, 1, 5], [6], [4], [2, 3, 7]], [[0, 1], [5, 6], [4], [2, 3, 7]], [[0], [1, 5, 6], [4], [2, 3, 7]], [[0, 1, 5, 6], [4], [2, 3, 7]]] :=
  of_decide_eq_true checkedBatch355.2.1

theorem checked357 : fastSearch 4 11 [5, 1, 0, 6, 4, 2, 3, 7] = out357 :=
  of_decide_eq_true checkedBatch355.2.2.1

theorem checked358 : fastSearch 4 10 [5, 0, 2, 1, 4, 6, 7, 3] = out358 :=
  of_decide_eq_true checkedBatch355.2.2.2.1

theorem checked359 : fastSearch 4 10 [5, 0, 6, 4, 2, 1, 7, 3] = out359 :=
  of_decide_eq_true checkedBatch355.2.2.2.2

end MarkedDeterminantCoverage4
