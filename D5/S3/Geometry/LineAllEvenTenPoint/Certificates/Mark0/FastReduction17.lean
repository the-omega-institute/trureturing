/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction17
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction17.next340
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out341 : List Schedule := []

def out342 : List Schedule := []

def out343 : List Schedule := []

def out344 : List Schedule := []

private theorem checkedBatch340 :
    (decide (fastNext 0 [0, 5, 2, 6, 1, 3, 4, 7] = [[[0], [5], [2, 6], [1, 3], [4], [7]],
      [[0], [5], [2, 6], [1], [3, 4], [7]],
      [[0], [5], [2], [6], [1, 3, 4], [7]],
      [[0, 5], [2], [6], [1, 3, 4], [7]],
      [[0], [5], [2, 6], [1], [3], [4, 7]],
      [[0], [5], [2], [6], [1, 3], [4, 7]],
      [[0, 5], [2, 6], [1, 3], [4, 7]],
      [[0], [5], [2], [6], [1], [3, 4, 7]],
      [[0, 5], [2], [6], [1], [3, 4, 7]],
      [[0, 5], [2], [6], [1, 3, 4, 7]],
      [[0, 5], [2, 6], [1, 3, 4, 7]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 2, 1, 6, 4, 3, 7] = out341) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 5, 6, 1, 4, 3, 7] = out342) = true) ∧
    (decide (fastSearch 0 10 [5, 2, 0, 6, 1, 4, 3, 7] = out343) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 2, 1, 6, 3, 7, 4] = out344) = true) := by decide +kernel

theorem next340 : fastNext 0 [0, 5, 2, 6, 1, 3, 4, 7] = [[[0], [5], [2, 6], [1, 3], [4], [7]], [[0], [5], [2, 6], [1], [3, 4], [7]], [[0], [5], [2], [6], [1, 3, 4], [7]], [[0, 5], [2], [6], [1, 3, 4], [7]], [[0], [5], [2, 6], [1], [3], [4, 7]], [[0], [5], [2], [6], [1, 3], [4, 7]], [[0, 5], [2, 6], [1, 3], [4, 7]], [[0], [5], [2], [6], [1], [3, 4, 7]], [[0, 5], [2], [6], [1], [3, 4, 7]], [[0, 5], [2], [6], [1, 3, 4, 7]], [[0, 5], [2, 6], [1, 3, 4, 7]]] :=
  of_decide_eq_true checkedBatch340.1

theorem checked341 : fastSearch 0 10 [0, 5, 2, 1, 6, 4, 3, 7] = out341 :=
  of_decide_eq_true checkedBatch340.2.1

theorem checked342 : fastSearch 0 10 [0, 2, 5, 6, 1, 4, 3, 7] = out342 :=
  of_decide_eq_true checkedBatch340.2.2.1

theorem checked343 : fastSearch 0 10 [5, 2, 0, 6, 1, 4, 3, 7] = out343 :=
  of_decide_eq_true checkedBatch340.2.2.2.1

theorem checked344 : fastSearch 0 10 [0, 5, 2, 1, 6, 3, 7, 4] = out344 :=
  of_decide_eq_true checkedBatch340.2.2.2.2

def out345 : List Schedule := []

def out346 : List Schedule := []

def out347 : List Schedule := []

def out348 : List Schedule := []

def out349 : List Schedule := []

private theorem checkedBatch345 :
    (decide (fastSearch 0 9 [0, 6, 5, 2, 1, 3, 7, 4] = out345) = true) ∧
    (decide (fastSearch 0 9 [0, 2, 6, 5, 3, 1, 7, 4] = out346) = true) ∧
    (decide (fastSearch 0 9 [6, 5, 2, 0, 3, 1, 7, 4] = out347) = true) ∧
    (decide (fastSearch 0 9 [0, 5, 2, 6, 1, 7, 3, 4] = out348) = true) ∧
    (decide (fastSearch 0 9 [0, 2, 6, 5, 1, 7, 3, 4] = out349) = true) := by decide +kernel

theorem checked345 : fastSearch 0 9 [0, 6, 5, 2, 1, 3, 7, 4] = out345 :=
  of_decide_eq_true checkedBatch345.1

theorem checked346 : fastSearch 0 9 [0, 2, 6, 5, 3, 1, 7, 4] = out346 :=
  of_decide_eq_true checkedBatch345.2.1

theorem checked347 : fastSearch 0 9 [6, 5, 2, 0, 3, 1, 7, 4] = out347 :=
  of_decide_eq_true checkedBatch345.2.2.1

theorem checked348 : fastSearch 0 9 [0, 5, 2, 6, 1, 7, 3, 4] = out348 :=
  of_decide_eq_true checkedBatch345.2.2.2.1

theorem checked349 : fastSearch 0 9 [0, 2, 6, 5, 1, 7, 3, 4] = out349 :=
  of_decide_eq_true checkedBatch345.2.2.2.2

def out350 : List Schedule := []

def out351 : List Schedule := []

def out352 : List Schedule := []

def out353 : List Schedule := []

def out354 : List Schedule := []

private theorem checkedBatch350 :
    (decide (fastSearch 0 9 [6, 5, 2, 0, 1, 7, 3, 4] = out350) = true) ∧
    (decide (fastSearch 0 9 [0, 2, 5, 6, 7, 3, 1, 4] = out351) = true) ∧
    (decide (fastSearch 0 9 [2, 0, 5, 6, 7, 3, 1, 4] = out352) = true) ∧
    (decide (fastSearch 0 9 [5, 2, 0, 6, 7, 3, 1, 4] = out353) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 5, 2, 7, 3, 1, 4] = out354) = true) := by decide +kernel

theorem checked350 : fastSearch 0 9 [6, 5, 2, 0, 1, 7, 3, 4] = out350 :=
  of_decide_eq_true checkedBatch350.1

theorem checked351 : fastSearch 0 9 [0, 2, 5, 6, 7, 3, 1, 4] = out351 :=
  of_decide_eq_true checkedBatch350.2.1

theorem checked352 : fastSearch 0 9 [2, 0, 5, 6, 7, 3, 1, 4] = out352 :=
  of_decide_eq_true checkedBatch350.2.2.1

theorem checked353 : fastSearch 0 9 [5, 2, 0, 6, 7, 3, 1, 4] = out353 :=
  of_decide_eq_true checkedBatch350.2.2.2.1

theorem checked354 : fastSearch 0 9 [0, 6, 5, 2, 7, 3, 1, 4] = out354 :=
  of_decide_eq_true checkedBatch350.2.2.2.2

def out355 : List Schedule := []

def out357 : List Schedule := []

def out358 : List Schedule := []

def out359 : List Schedule := []

private theorem checkedBatch355 :
    (decide (fastSearch 0 9 [6, 5, 2, 0, 7, 3, 1, 4] = out355) = true) ∧
    (decide (fastNext 0 [0, 2, 5, 6, 1, 3, 7, 4] = [[[0], [2, 5, 6], [1], [3], [7], [4]],
      [[0], [2, 5], [6], [1, 3], [7], [4]],
      [[0], [2], [5, 6], [1, 3], [7], [4]],
      [[0, 2, 5, 6], [1, 3], [7], [4]],
      [[0], [2, 5], [6], [1], [3, 7], [4]],
      [[0], [2], [5, 6], [1], [3, 7], [4]],
      [[0, 2, 5, 6], [1], [3, 7], [4]],
      [[0], [2], [5], [6], [1, 3, 7], [4]],
      [[0, 2], [5], [6], [1, 3, 7], [4]],
      [[0, 2, 5], [6], [1, 3, 7], [4]],
      [[0], [2, 5, 6], [1, 3, 7], [4]],
      [[0, 2, 5, 6], [1, 3, 7], [4]]]) = true) ∧
    (decide (fastSearch 0 10 [5, 2, 0, 6, 1, 3, 7, 4] = out357) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 5, 1, 6, 7, 4, 3] = out358) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 5, 1, 6, 7, 4, 3] = out359) = true) := by decide +kernel

theorem checked355 : fastSearch 0 9 [6, 5, 2, 0, 7, 3, 1, 4] = out355 :=
  of_decide_eq_true checkedBatch355.1

theorem next356 : fastNext 0 [0, 2, 5, 6, 1, 3, 7, 4] = [[[0], [2, 5, 6], [1], [3], [7], [4]], [[0], [2, 5], [6], [1, 3], [7], [4]], [[0], [2], [5, 6], [1, 3], [7], [4]], [[0, 2, 5, 6], [1, 3], [7], [4]], [[0], [2, 5], [6], [1], [3, 7], [4]], [[0], [2], [5, 6], [1], [3, 7], [4]], [[0, 2, 5, 6], [1], [3, 7], [4]], [[0], [2], [5], [6], [1, 3, 7], [4]], [[0, 2], [5], [6], [1, 3, 7], [4]], [[0, 2, 5], [6], [1, 3, 7], [4]], [[0], [2, 5, 6], [1, 3, 7], [4]], [[0, 2, 5, 6], [1, 3, 7], [4]]] :=
  of_decide_eq_true checkedBatch355.2.1

theorem checked357 : fastSearch 0 10 [5, 2, 0, 6, 1, 3, 7, 4] = out357 :=
  of_decide_eq_true checkedBatch355.2.2.1

theorem checked358 : fastSearch 0 10 [0, 2, 5, 1, 6, 7, 4, 3] = out358 :=
  of_decide_eq_true checkedBatch355.2.2.2.1

theorem checked359 : fastSearch 0 10 [2, 0, 5, 1, 6, 7, 4, 3] = out359 :=
  of_decide_eq_true checkedBatch355.2.2.2.2

end MarkedDeterminantCoverage0
