/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction17
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction17.checked340
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out340 : List Schedule := []

def out341 : List Schedule := []

def out342 : List Schedule := []

def out343 : List Schedule := []

def out344 : List Schedule := []

private theorem checkedBatch340 :
    (decide (fastSearch 5 11 [4, 0, 3, 1, 6, 2, 5, 7] = out340) = true) ∧
    (decide (fastSearch 5 11 [4, 0, 1, 6, 3, 2, 5, 7] = out341) = true) ∧
    (decide (fastSearch 5 11 [0, 4, 6, 3, 1, 2, 5, 7] = out342) = true) ∧
    (decide (fastSearch 5 11 [0, 4, 6, 3, 1, 5, 2, 7] = out343) = true) ∧
    (decide (fastSearch 5 11 [0, 4, 6, 3, 1, 2, 7, 5] = out344) = true) := by decide +kernel

theorem checked340 : fastSearch 5 11 [4, 0, 3, 1, 6, 2, 5, 7] = out340 :=
  of_decide_eq_true checkedBatch340.1

theorem checked341 : fastSearch 5 11 [4, 0, 1, 6, 3, 2, 5, 7] = out341 :=
  of_decide_eq_true checkedBatch340.2.1

theorem checked342 : fastSearch 5 11 [0, 4, 6, 3, 1, 2, 5, 7] = out342 :=
  of_decide_eq_true checkedBatch340.2.2.1

theorem checked343 : fastSearch 5 11 [0, 4, 6, 3, 1, 5, 2, 7] = out343 :=
  of_decide_eq_true checkedBatch340.2.2.2.1

theorem checked344 : fastSearch 5 11 [0, 4, 6, 3, 1, 2, 7, 5] = out344 :=
  of_decide_eq_true checkedBatch340.2.2.2.2

def out345 : List Schedule := []

def out346 : List Schedule := []

def out347 : List Schedule := []

def out348 : List Schedule := []

def out349 : List Schedule := []

private theorem checkedBatch345 :
    (decide (fastSearch 5 11 [0, 4, 1, 3, 6, 7, 5, 2] = out345) = true) ∧
    (decide (fastSearch 5 11 [4, 0, 3, 1, 6, 7, 5, 2] = out346) = true) ∧
    (decide (fastSearch 5 11 [4, 0, 1, 6, 3, 7, 5, 2] = out347) = true) ∧
    (decide (fastSearch 5 11 [0, 4, 6, 3, 1, 7, 5, 2] = out348) = true) ∧
    (decide (fastSearch 5 11 [4, 0, 6, 3, 1, 7, 5, 2] = out349) = true) := by decide +kernel

theorem checked345 : fastSearch 5 11 [0, 4, 1, 3, 6, 7, 5, 2] = out345 :=
  of_decide_eq_true checkedBatch345.1

theorem checked346 : fastSearch 5 11 [4, 0, 3, 1, 6, 7, 5, 2] = out346 :=
  of_decide_eq_true checkedBatch345.2.1

theorem checked347 : fastSearch 5 11 [4, 0, 1, 6, 3, 7, 5, 2] = out347 :=
  of_decide_eq_true checkedBatch345.2.2.1

theorem checked348 : fastSearch 5 11 [0, 4, 6, 3, 1, 7, 5, 2] = out348 :=
  of_decide_eq_true checkedBatch345.2.2.2.1

theorem checked349 : fastSearch 5 11 [4, 0, 6, 3, 1, 7, 5, 2] = out349 :=
  of_decide_eq_true checkedBatch345.2.2.2.2

def out351 : List Schedule := []

def out353 : List Schedule := []

def out354 : List Schedule := []

private theorem checkedBatch350 :
    (decide (fastNext 5 [0, 4, 1, 3, 6, 2, 5, 7] = [[[0, 4], [1, 3], [6], [2], [5], [7]],
      [[0, 4], [1], [3, 6], [2], [5], [7]],
      [[0], [4], [1, 3, 6], [2], [5], [7]],
      [[0], [4], [1, 3, 6], [2, 5], [7]],
      [[0], [4], [1, 3, 6], [2], [5, 7]],
      [[0], [4], [1], [3], [6], [2, 5, 7]],
      [[0, 4], [1, 3], [6], [2, 5, 7]],
      [[0, 4], [1], [3, 6], [2, 5, 7]],
      [[0], [4], [1, 3, 6], [2, 5, 7]],
      [[0, 4], [1, 3, 6], [2, 5, 7]]]) = true) ∧
    (decide (fastSearch 5 12 [4, 1, 0, 3, 2, 6, 7, 5] = out351) = true) ∧
    (decide (fastNext 5 [0, 1, 4, 3, 2, 6, 5, 7] = [[[0, 1, 4], [3], [2], [6], [5], [7]],
      [[0, 1], [4], [3], [2, 6], [5], [7]],
      [[0], [1, 4], [3], [2, 6], [5], [7]],
      [[0, 1, 4], [3], [2], [6], [5, 7]]]) = true) ∧
    (decide (fastSearch 5 13 [0, 4, 3, 2, 1, 6, 5, 7] = out353) = true) ∧
    (decide (fastSearch 5 13 [4, 3, 2, 1, 0, 6, 5, 7] = out354) = true) := by decide +kernel

theorem next350 : fastNext 5 [0, 4, 1, 3, 6, 2, 5, 7] = [[[0, 4], [1, 3], [6], [2], [5], [7]], [[0, 4], [1], [3, 6], [2], [5], [7]], [[0], [4], [1, 3, 6], [2], [5], [7]], [[0], [4], [1, 3, 6], [2, 5], [7]], [[0], [4], [1, 3, 6], [2], [5, 7]], [[0], [4], [1], [3], [6], [2, 5, 7]], [[0, 4], [1, 3], [6], [2, 5, 7]], [[0, 4], [1], [3, 6], [2, 5, 7]], [[0], [4], [1, 3, 6], [2, 5, 7]], [[0, 4], [1, 3, 6], [2, 5, 7]]] :=
  of_decide_eq_true checkedBatch350.1

theorem checked351 : fastSearch 5 12 [4, 1, 0, 3, 2, 6, 7, 5] = out351 :=
  of_decide_eq_true checkedBatch350.2.1

theorem next352 : fastNext 5 [0, 1, 4, 3, 2, 6, 5, 7] = [[[0, 1, 4], [3], [2], [6], [5], [7]], [[0, 1], [4], [3], [2, 6], [5], [7]], [[0], [1, 4], [3], [2, 6], [5], [7]], [[0, 1, 4], [3], [2], [6], [5, 7]]] :=
  of_decide_eq_true checkedBatch350.2.2.1

theorem checked353 : fastSearch 5 13 [0, 4, 3, 2, 1, 6, 5, 7] = out353 :=
  of_decide_eq_true checkedBatch350.2.2.2.1

theorem checked354 : fastSearch 5 13 [4, 3, 2, 1, 0, 6, 5, 7] = out354 :=
  of_decide_eq_true checkedBatch350.2.2.2.2

def out355 : List Schedule := []

def out356 : List Schedule := [[[[1], [6], [2], [0, 5], [3, 4, 7]], [[1, 6], [2], [5], [0, 7], [4], [3]], [[6], [1, 2, 5, 7], [0, 4], [3]], [[6], [7], [5], [2], [1, 4], [0, 3]], [[6], [7], [5], [2, 4], [1, 3], [0]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

def out357 : List Schedule := []

def out358 : List Schedule := []

private theorem checkedBatch355 :
    (decide (fastSearch 5 11 [1, 6, 2, 0, 3, 5, 4, 7] = out355) = true) ∧
    (decide (fastSearch 5 11 [1, 6, 2, 0, 5, 3, 4, 7] = out356) = true) ∧
    (decide (fastSearch 5 11 [1, 2, 0, 6, 3, 5, 7, 4] = out357) = true) ∧
    (decide (fastSearch 5 11 [1, 0, 6, 2, 3, 5, 7, 4] = out358) = true) ∧
    (decide (fastNext 5 [1, 0, 2, 6, 3, 5, 4, 7] = [[[1], [0, 2, 6], [3], [5], [4], [7]],
      [[1], [0, 2, 6], [3, 5], [4], [7]],
      [[1], [0, 2], [6], [3], [5], [4, 7]],
      [[1], [0], [2, 6], [3], [5], [4, 7]]]) = true) := by decide +kernel

theorem checked355 : fastSearch 5 11 [1, 6, 2, 0, 3, 5, 4, 7] = out355 :=
  of_decide_eq_true checkedBatch355.1

theorem checked356 : fastSearch 5 11 [1, 6, 2, 0, 5, 3, 4, 7] = out356 :=
  of_decide_eq_true checkedBatch355.2.1

theorem checked357 : fastSearch 5 11 [1, 2, 0, 6, 3, 5, 7, 4] = out357 :=
  of_decide_eq_true checkedBatch355.2.2.1

theorem checked358 : fastSearch 5 11 [1, 0, 6, 2, 3, 5, 7, 4] = out358 :=
  of_decide_eq_true checkedBatch355.2.2.2.1

theorem next359 : fastNext 5 [1, 0, 2, 6, 3, 5, 4, 7] = [[[1], [0, 2, 6], [3], [5], [4], [7]], [[1], [0, 2, 6], [3, 5], [4], [7]], [[1], [0, 2], [6], [3], [5], [4, 7]], [[1], [0], [2, 6], [3], [5], [4, 7]]] :=
  of_decide_eq_true checkedBatch355.2.2.2.2

end MarkedDeterminantCoverage5
