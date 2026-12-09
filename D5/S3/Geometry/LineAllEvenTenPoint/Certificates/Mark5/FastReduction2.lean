/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction2
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction2.checked40
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out40 : List Schedule := []

def out41 : List Schedule := [[[[3], [1, 4, 7], [0, 5], [2], [6]], [[3], [7], [4], [1, 5], [0, 2, 6]], [[3, 7], [4], [5], [1, 6], [2], [0]], [[7], [3, 4, 5, 6], [1, 2], [0]]]]

def out42 : List Schedule := []

def out43 : List Schedule := []

def out44 : List Schedule := []

private theorem checkedBatch40 :
    (decide (fastSearch 5 9 [4, 3, 1, 0, 7, 5, 2, 6] = out40) = true) ∧
    (decide (fastSearch 5 9 [3, 1, 4, 7, 0, 5, 2, 6] = out41) = true) ∧
    (decide (fastSearch 5 9 [1, 4, 3, 7, 0, 5, 2, 6] = out42) = true) ∧
    (decide (fastSearch 5 9 [3, 1, 4, 0, 7, 5, 6, 2] = out43) = true) ∧
    (decide (fastSearch 5 9 [1, 4, 3, 0, 7, 5, 6, 2] = out44) = true) := by decide +kernel

theorem checked40 : fastSearch 5 9 [4, 3, 1, 0, 7, 5, 2, 6] = out40 :=
  of_decide_eq_true checkedBatch40.1

theorem checked41 : fastSearch 5 9 [3, 1, 4, 7, 0, 5, 2, 6] = out41 :=
  of_decide_eq_true checkedBatch40.2.1

theorem checked42 : fastSearch 5 9 [1, 4, 3, 7, 0, 5, 2, 6] = out42 :=
  of_decide_eq_true checkedBatch40.2.2.1

theorem checked43 : fastSearch 5 9 [3, 1, 4, 0, 7, 5, 6, 2] = out43 :=
  of_decide_eq_true checkedBatch40.2.2.2.1

theorem checked44 : fastSearch 5 9 [1, 4, 3, 0, 7, 5, 6, 2] = out44 :=
  of_decide_eq_true checkedBatch40.2.2.2.2

def out45 : List Schedule := []

def out46 : List Schedule := []

def out48 : List Schedule := []

def out49 : List Schedule := []

private theorem checkedBatch45 :
    (decide (fastSearch 5 9 [1, 3, 4, 7, 0, 5, 6, 2] = out45) = true) ∧
    (decide (fastSearch 5 9 [4, 3, 1, 7, 0, 5, 6, 2] = out46) = true) ∧
    (decide (fastNext 5 [1, 3, 4, 0, 7, 5, 2, 6] = [[[1, 3, 4], [0], [7], [5], [2], [6]],
      [[1, 3], [4], [0, 7], [5], [2], [6]],
      [[1], [3, 4], [0, 7], [5], [2], [6]],
      [[1, 3], [4], [0], [7], [5], [2, 6]],
      [[1], [3, 4], [0], [7], [5], [2, 6]],
      [[1], [3], [4], [0, 7], [5], [2, 6]],
      [[1, 3, 4], [0, 7], [5], [2, 6]]]) = true) ∧
    (decide (fastSearch 5 10 [4, 3, 1, 0, 7, 5, 2, 6] = out48) = true) ∧
    (decide (fastSearch 5 10 [3, 1, 4, 7, 5, 2, 0, 6] = out49) = true) := by decide +kernel

theorem checked45 : fastSearch 5 9 [1, 3, 4, 7, 0, 5, 6, 2] = out45 :=
  of_decide_eq_true checkedBatch45.1

theorem checked46 : fastSearch 5 9 [4, 3, 1, 7, 0, 5, 6, 2] = out46 :=
  of_decide_eq_true checkedBatch45.2.1

theorem next47 : fastNext 5 [1, 3, 4, 0, 7, 5, 2, 6] = [[[1, 3, 4], [0], [7], [5], [2], [6]], [[1, 3], [4], [0, 7], [5], [2], [6]], [[1], [3, 4], [0, 7], [5], [2], [6]], [[1, 3], [4], [0], [7], [5], [2, 6]], [[1], [3, 4], [0], [7], [5], [2, 6]], [[1], [3], [4], [0, 7], [5], [2, 6]], [[1, 3, 4], [0, 7], [5], [2, 6]]] :=
  of_decide_eq_true checkedBatch45.2.2.1

theorem checked48 : fastSearch 5 10 [4, 3, 1, 0, 7, 5, 2, 6] = out48 :=
  of_decide_eq_true checkedBatch45.2.2.2.1

theorem checked49 : fastSearch 5 10 [3, 1, 4, 7, 5, 2, 0, 6] = out49 :=
  of_decide_eq_true checkedBatch45.2.2.2.2

def out50 : List Schedule := []

def out51 : List Schedule := []

def out53 : List Schedule := []

def out54 : List Schedule := []

private theorem checkedBatch50 :
    (decide (fastSearch 5 10 [1, 4, 3, 7, 5, 2, 0, 6] = out50) = true) ∧
    (decide (fastSearch 5 10 [4, 3, 1, 7, 5, 2, 0, 6] = out51) = true) ∧
    (decide (fastNext 5 [1, 3, 4, 0, 2, 5, 7, 6] = [[[1, 3, 4], [0], [2], [5], [7], [6]],
      [[1, 3], [4], [0, 2], [5], [7], [6]],
      [[1], [3, 4], [0, 2], [5], [7], [6]],
      [[1, 3, 4], [0], [2, 5], [7], [6]],
      [[1, 3, 4], [0, 2, 5], [7], [6]],
      [[1, 3, 4], [0], [2], [5, 7], [6]],
      [[1], [3], [4], [0], [2, 5, 7], [6]],
      [[1, 3, 4], [0], [2, 5, 7], [6]],
      [[1, 3], [4], [0, 2, 5, 7], [6]],
      [[1], [3, 4], [0, 2, 5, 7], [6]],
      [[1, 3, 4], [0, 2, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 5 11 [3, 1, 4, 0, 5, 2, 7, 6] = out53) = true) ∧
    (decide (fastSearch 5 11 [3, 1, 4, 0, 2, 7, 6, 5] = out54) = true) := by decide +kernel

theorem checked50 : fastSearch 5 10 [1, 4, 3, 7, 5, 2, 0, 6] = out50 :=
  of_decide_eq_true checkedBatch50.1

theorem checked51 : fastSearch 5 10 [4, 3, 1, 7, 5, 2, 0, 6] = out51 :=
  of_decide_eq_true checkedBatch50.2.1

theorem next52 : fastNext 5 [1, 3, 4, 0, 2, 5, 7, 6] = [[[1, 3, 4], [0], [2], [5], [7], [6]], [[1, 3], [4], [0, 2], [5], [7], [6]], [[1], [3, 4], [0, 2], [5], [7], [6]], [[1, 3, 4], [0], [2, 5], [7], [6]], [[1, 3, 4], [0, 2, 5], [7], [6]], [[1, 3, 4], [0], [2], [5, 7], [6]], [[1], [3], [4], [0], [2, 5, 7], [6]], [[1, 3, 4], [0], [2, 5, 7], [6]], [[1, 3], [4], [0, 2, 5, 7], [6]], [[1], [3, 4], [0, 2, 5, 7], [6]], [[1, 3, 4], [0, 2, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch50.2.2.1

theorem checked53 : fastSearch 5 11 [3, 1, 4, 0, 5, 2, 7, 6] = out53 :=
  of_decide_eq_true checkedBatch50.2.2.2.1

theorem checked54 : fastSearch 5 11 [3, 1, 4, 0, 2, 7, 6, 5] = out54 :=
  of_decide_eq_true checkedBatch50.2.2.2.2

def out55 : List Schedule := []

def out56 : List Schedule := []

def out57 : List Schedule := []

def out59 : List Schedule := []

private theorem checkedBatch55 :
    (decide (fastSearch 5 11 [3, 1, 0, 4, 7, 6, 5, 2] = out55) = true) ∧
    (decide (fastSearch 5 11 [1, 3, 4, 0, 7, 6, 5, 2] = out56) = true) ∧
    (decide (fastSearch 5 11 [3, 1, 4, 0, 7, 6, 5, 2] = out57) = true) ∧
    (decide (fastNext 5 [1, 3, 0, 4, 2, 5, 6, 7] = [[[1, 3], [0, 4], [2], [5], [6], [7]],
      [[1], [3], [0], [4], [2, 5, 6], [7]],
      [[1, 3], [0, 4], [2, 5, 6], [7]],
      [[1, 3], [0], [4], [2], [5], [6, 7]],
      [[1], [3], [0, 4], [2], [5], [6, 7]],
      [[1, 3], [0, 4], [2, 5], [6, 7]],
      [[1, 3], [0, 4], [2], [5, 6, 7]],
      [[1, 3], [0], [4], [2, 5, 6, 7]],
      [[1], [3], [0, 4], [2, 5, 6, 7]],
      [[1, 3], [0, 4], [2, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 5 11 [1, 3, 0, 6, 2, 5, 4, 7] = out59) = true) := by decide +kernel

theorem checked55 : fastSearch 5 11 [3, 1, 0, 4, 7, 6, 5, 2] = out55 :=
  of_decide_eq_true checkedBatch55.1

theorem checked56 : fastSearch 5 11 [1, 3, 4, 0, 7, 6, 5, 2] = out56 :=
  of_decide_eq_true checkedBatch55.2.1

theorem checked57 : fastSearch 5 11 [3, 1, 4, 0, 7, 6, 5, 2] = out57 :=
  of_decide_eq_true checkedBatch55.2.2.1

theorem next58 : fastNext 5 [1, 3, 0, 4, 2, 5, 6, 7] = [[[1, 3], [0, 4], [2], [5], [6], [7]], [[1], [3], [0], [4], [2, 5, 6], [7]], [[1, 3], [0, 4], [2, 5, 6], [7]], [[1, 3], [0], [4], [2], [5], [6, 7]], [[1], [3], [0, 4], [2], [5], [6, 7]], [[1, 3], [0, 4], [2, 5], [6, 7]], [[1, 3], [0, 4], [2], [5, 6, 7]], [[1, 3], [0], [4], [2, 5, 6, 7]], [[1], [3], [0, 4], [2, 5, 6, 7]], [[1, 3], [0, 4], [2, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch55.2.2.2.1

theorem checked59 : fastSearch 5 11 [1, 3, 0, 6, 2, 5, 4, 7] = out59 :=
  of_decide_eq_true checkedBatch55.2.2.2.2

end MarkedDeterminantCoverage5
