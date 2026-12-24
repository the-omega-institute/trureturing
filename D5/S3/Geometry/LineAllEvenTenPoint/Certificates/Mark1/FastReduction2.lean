/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction2
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction2.next40
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out41 : List Schedule := []

def out42 : List Schedule := []

def out43 : List Schedule := []

def out44 : List Schedule := []

private theorem checkedBatch40 :
    (decide (fastNext 1 [1, 4, 0, 5, 3, 6, 2, 7] = [[[1], [4], [0, 5], [3, 6], [2], [7]],
      [[1], [4], [0, 5], [3], [6], [2, 7]],
      [[1], [4], [0], [5], [3, 6], [2, 7]],
      [[1, 4], [0, 5], [3, 6], [2, 7]]]) = true) ∧
    (decide (fastSearch 1 11 [1, 4, 3, 0, 5, 2, 7, 6] = out41) = true) ∧
    (decide (fastSearch 1 11 [1, 4, 0, 5, 3, 2, 7, 6] = out42) = true) ∧
    (decide (fastSearch 1 11 [1, 4, 0, 3, 5, 7, 6, 2] = out43) = true) ∧
    (decide (fastSearch 1 11 [4, 1, 0, 3, 5, 7, 6, 2] = out44) = true) := by decide +kernel

theorem next40 : fastNext 1 [1, 4, 0, 5, 3, 6, 2, 7] = [[[1], [4], [0, 5], [3, 6], [2], [7]], [[1], [4], [0, 5], [3], [6], [2, 7]], [[1], [4], [0], [5], [3, 6], [2, 7]], [[1, 4], [0, 5], [3, 6], [2, 7]]] :=
  of_decide_eq_true checkedBatch40.1

theorem checked41 : fastSearch 1 11 [1, 4, 3, 0, 5, 2, 7, 6] = out41 :=
  of_decide_eq_true checkedBatch40.2.1

theorem checked42 : fastSearch 1 11 [1, 4, 0, 5, 3, 2, 7, 6] = out42 :=
  of_decide_eq_true checkedBatch40.2.2.1

theorem checked43 : fastSearch 1 11 [1, 4, 0, 3, 5, 7, 6, 2] = out43 :=
  of_decide_eq_true checkedBatch40.2.2.2.1

theorem checked44 : fastSearch 1 11 [4, 1, 0, 3, 5, 7, 6, 2] = out44 :=
  of_decide_eq_true checkedBatch40.2.2.2.2

def out45 : List Schedule := []

def out46 : List Schedule := []

def out48 : List Schedule := []

def out49 : List Schedule := []

private theorem checkedBatch45 :
    (decide (fastSearch 1 11 [1, 4, 5, 3, 0, 7, 6, 2] = out45) = true) ∧
    (decide (fastSearch 1 11 [4, 1, 5, 3, 0, 7, 6, 2] = out46) = true) ∧
    (decide (fastNext 1 [1, 4, 0, 3, 5, 2, 6, 7] = [[[1], [4], [0, 3, 5], [2], [6], [7]],
      [[1, 4], [0, 3, 5], [2], [6], [7]],
      [[1], [4], [0, 3], [5], [2, 6], [7]],
      [[1], [4], [0], [3, 5], [2, 6], [7]],
      [[1], [4], [0, 3], [5], [2], [6, 7]],
      [[1], [4], [0], [3, 5], [2], [6, 7]],
      [[1], [4], [0], [3], [5], [2, 6, 7]],
      [[1, 4], [0], [3], [5], [2, 6, 7]],
      [[1], [4], [0, 3, 5], [2, 6, 7]],
      [[1, 4], [0, 3, 5], [2, 6, 7]]]) = true) ∧
    (decide (fastSearch 1 11 [1, 4, 3, 0, 6, 2, 5, 7] = out48) = true) ∧
    (decide (fastSearch 1 11 [1, 4, 3, 0, 2, 6, 7, 5] = out49) = true) := by decide +kernel

theorem checked45 : fastSearch 1 11 [1, 4, 5, 3, 0, 7, 6, 2] = out45 :=
  of_decide_eq_true checkedBatch45.1

theorem checked46 : fastSearch 1 11 [4, 1, 5, 3, 0, 7, 6, 2] = out46 :=
  of_decide_eq_true checkedBatch45.2.1

theorem next47 : fastNext 1 [1, 4, 0, 3, 5, 2, 6, 7] = [[[1], [4], [0, 3, 5], [2], [6], [7]], [[1, 4], [0, 3, 5], [2], [6], [7]], [[1], [4], [0, 3], [5], [2, 6], [7]], [[1], [4], [0], [3, 5], [2, 6], [7]], [[1], [4], [0, 3], [5], [2], [6, 7]], [[1], [4], [0], [3, 5], [2], [6, 7]], [[1], [4], [0], [3], [5], [2, 6, 7]], [[1, 4], [0], [3], [5], [2, 6, 7]], [[1], [4], [0, 3, 5], [2, 6, 7]], [[1, 4], [0, 3, 5], [2, 6, 7]]] :=
  of_decide_eq_true checkedBatch45.2.2.1

theorem checked48 : fastSearch 1 11 [1, 4, 3, 0, 6, 2, 5, 7] = out48 :=
  of_decide_eq_true checkedBatch45.2.2.2.1

theorem checked49 : fastSearch 1 11 [1, 4, 3, 0, 2, 6, 7, 5] = out49 :=
  of_decide_eq_true checkedBatch45.2.2.2.2

def out50 : List Schedule := []

def out51 : List Schedule := []

def out53 : List Schedule := []

def out54 : List Schedule := []

private theorem checkedBatch50 :
    (decide (fastSearch 1 11 [1, 4, 0, 3, 6, 2, 7, 5] = out50) = true) ∧
    (decide (fastSearch 1 11 [4, 1, 3, 0, 6, 2, 7, 5] = out51) = true) ∧
    (decide (fastNext 1 [1, 4, 0, 3, 2, 6, 5, 7] = [[[1], [4], [0, 3], [2, 6], [5], [7]],
      [[1], [4], [0, 3], [2], [6], [5, 7]],
      [[1], [4], [0], [3], [2, 6], [5, 7]],
      [[1, 4], [0, 3], [2, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 1 11 [1, 4, 3, 0, 2, 7, 5, 6] = out53) = true) ∧
    (decide (fastSearch 1 11 [1, 4, 0, 3, 7, 5, 2, 6] = out54) = true) := by decide +kernel

theorem checked50 : fastSearch 1 11 [1, 4, 0, 3, 6, 2, 7, 5] = out50 :=
  of_decide_eq_true checkedBatch50.1

theorem checked51 : fastSearch 1 11 [4, 1, 3, 0, 6, 2, 7, 5] = out51 :=
  of_decide_eq_true checkedBatch50.2.1

theorem next52 : fastNext 1 [1, 4, 0, 3, 2, 6, 5, 7] = [[[1], [4], [0, 3], [2, 6], [5], [7]], [[1], [4], [0, 3], [2], [6], [5, 7]], [[1], [4], [0], [3], [2, 6], [5, 7]], [[1, 4], [0, 3], [2, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch50.2.2.1

theorem checked53 : fastSearch 1 11 [1, 4, 3, 0, 2, 7, 5, 6] = out53 :=
  of_decide_eq_true checkedBatch50.2.2.2.1

theorem checked54 : fastSearch 1 11 [1, 4, 0, 3, 7, 5, 2, 6] = out54 :=
  of_decide_eq_true checkedBatch50.2.2.2.2

def out55 : List Schedule := []

def out57 : List Schedule := []

def out58 : List Schedule := []

def out59 : List Schedule := []

private theorem checkedBatch55 :
    (decide (fastSearch 1 11 [4, 1, 0, 3, 7, 5, 2, 6] = out55) = true) ∧
    (decide (fastNext 1 [1, 4, 0, 3, 2, 5, 7, 6] = [[[1], [4], [0, 3], [2, 5], [7], [6]],
      [[1], [4], [0, 3], [2], [5, 7], [6]],
      [[1], [4], [0], [3], [2, 5, 7], [6]],
      [[1, 4], [0], [3], [2, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 1 11 [1, 4, 0, 3, 5, 7, 2, 6] = out57) = true) ∧
    (decide (fastSearch 1 10 [1, 5, 4, 0, 3, 7, 2, 6] = out58) = true) ∧
    (decide (fastSearch 1 10 [1, 4, 0, 5, 7, 3, 2, 6] = out59) = true) := by decide +kernel

theorem checked55 : fastSearch 1 11 [4, 1, 0, 3, 7, 5, 2, 6] = out55 :=
  of_decide_eq_true checkedBatch55.1

theorem next56 : fastNext 1 [1, 4, 0, 3, 2, 5, 7, 6] = [[[1], [4], [0, 3], [2, 5], [7], [6]], [[1], [4], [0, 3], [2], [5, 7], [6]], [[1], [4], [0], [3], [2, 5, 7], [6]], [[1, 4], [0], [3], [2, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch55.2.1

theorem checked57 : fastSearch 1 11 [1, 4, 0, 3, 5, 7, 2, 6] = out57 :=
  of_decide_eq_true checkedBatch55.2.2.1

theorem checked58 : fastSearch 1 10 [1, 5, 4, 0, 3, 7, 2, 6] = out58 :=
  of_decide_eq_true checkedBatch55.2.2.2.1

theorem checked59 : fastSearch 1 10 [1, 4, 0, 5, 7, 3, 2, 6] = out59 :=
  of_decide_eq_true checkedBatch55.2.2.2.2

end MarkedDeterminantCoverage1
