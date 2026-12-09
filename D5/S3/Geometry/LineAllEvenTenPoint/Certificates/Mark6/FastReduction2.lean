/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction2
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction2.checked40
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out40 : List Schedule := []

def out41 : List Schedule := []

def out42 : List Schedule := []

def out43 : List Schedule := []

private theorem checkedBatch40 :
    (decide (fastSearch 6 11 [3, 1, 4, 0, 6, 5, 2, 7] = out40) = true) ∧
    (decide (fastSearch 6 10 [3, 4, 1, 5, 0, 2, 7, 6] = out41) = true) ∧
    (decide (fastSearch 6 10 [3, 4, 1, 0, 5, 7, 2, 6] = out42) = true) ∧
    (decide (fastSearch 6 10 [3, 1, 4, 5, 0, 7, 2, 6] = out43) = true) ∧
    (decide (fastNext 6 [3, 1, 4, 0, 5, 2, 7, 6] = [[[3], [1, 4], [0, 5], [2], [7], [6]],
      [[3], [1, 4], [0], [5], [2, 7], [6]],
      [[3], [1], [4], [0, 5], [2, 7], [6]]]) = true) := by decide +kernel

theorem checked40 : fastSearch 6 11 [3, 1, 4, 0, 6, 5, 2, 7] = out40 :=
  of_decide_eq_true checkedBatch40.1

theorem checked41 : fastSearch 6 10 [3, 4, 1, 5, 0, 2, 7, 6] = out41 :=
  of_decide_eq_true checkedBatch40.2.1

theorem checked42 : fastSearch 6 10 [3, 4, 1, 0, 5, 7, 2, 6] = out42 :=
  of_decide_eq_true checkedBatch40.2.2.1

theorem checked43 : fastSearch 6 10 [3, 1, 4, 5, 0, 7, 2, 6] = out43 :=
  of_decide_eq_true checkedBatch40.2.2.2.1

theorem next44 : fastNext 6 [3, 1, 4, 0, 5, 2, 7, 6] = [[[3], [1, 4], [0, 5], [2], [7], [6]], [[3], [1, 4], [0], [5], [2, 7], [6]], [[3], [1], [4], [0, 5], [2, 7], [6]]] :=
  of_decide_eq_true checkedBatch40.2.2.2.2

def out45 : List Schedule := []

def out46 : List Schedule := []

def out47 : List Schedule := []

def out48 : List Schedule := []

def out49 : List Schedule := []

private theorem checkedBatch45 :
    (decide (fastSearch 6 11 [1, 3, 0, 4, 2, 7, 6, 5] = out45) = true) ∧
    (decide (fastSearch 6 11 [3, 1, 4, 0, 2, 7, 6, 5] = out46) = true) ∧
    (decide (fastSearch 6 11 [3, 1, 0, 4, 7, 6, 5, 2] = out47) = true) ∧
    (decide (fastSearch 6 11 [1, 3, 4, 0, 7, 6, 5, 2] = out48) = true) ∧
    (decide (fastSearch 6 11 [3, 1, 4, 0, 7, 6, 5, 2] = out49) = true) := by decide +kernel

theorem checked45 : fastSearch 6 11 [1, 3, 0, 4, 2, 7, 6, 5] = out45 :=
  of_decide_eq_true checkedBatch45.1

theorem checked46 : fastSearch 6 11 [3, 1, 4, 0, 2, 7, 6, 5] = out46 :=
  of_decide_eq_true checkedBatch45.2.1

theorem checked47 : fastSearch 6 11 [3, 1, 0, 4, 7, 6, 5, 2] = out47 :=
  of_decide_eq_true checkedBatch45.2.2.1

theorem checked48 : fastSearch 6 11 [1, 3, 4, 0, 7, 6, 5, 2] = out48 :=
  of_decide_eq_true checkedBatch45.2.2.2.1

theorem checked49 : fastSearch 6 11 [3, 1, 4, 0, 7, 6, 5, 2] = out49 :=
  of_decide_eq_true checkedBatch45.2.2.2.2

def out51 : List Schedule := []

def out52 : List Schedule := []

def out53 : List Schedule := []

def out54 : List Schedule := []

private theorem checkedBatch50 :
    (decide (fastNext 6 [1, 3, 0, 4, 2, 5, 6, 7] = [[[1, 3], [0, 4], [2], [5], [6], [7]],
      [[1, 3], [0], [4], [2, 5], [6], [7]],
      [[1], [3], [0, 4], [2, 5], [6], [7]],
      [[1, 3], [0, 4], [2, 5, 6], [7]],
      [[1, 3], [0, 4], [2, 5], [6, 7]],
      [[1], [3], [0], [4], [2], [5, 6, 7]],
      [[1, 3], [0, 4], [2], [5, 6, 7]],
      [[1, 3], [0], [4], [2, 5, 6, 7]],
      [[1], [3], [0, 4], [2, 5, 6, 7]],
      [[1, 3], [0, 4], [2, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 11 [3, 1, 2, 0, 5, 4, 6, 7] = out51) = true) ∧
    (decide (fastSearch 6 11 [3, 1, 0, 5, 2, 4, 6, 7] = out52) = true) ∧
    (decide (fastSearch 6 11 [1, 3, 5, 2, 0, 4, 6, 7] = out53) = true) ∧
    (decide (fastSearch 6 11 [1, 3, 5, 2, 0, 6, 4, 7] = out54) = true) := by decide +kernel

theorem next50 : fastNext 6 [1, 3, 0, 4, 2, 5, 6, 7] = [[[1, 3], [0, 4], [2], [5], [6], [7]], [[1, 3], [0], [4], [2, 5], [6], [7]], [[1], [3], [0, 4], [2, 5], [6], [7]], [[1, 3], [0, 4], [2, 5, 6], [7]], [[1, 3], [0, 4], [2, 5], [6, 7]], [[1], [3], [0], [4], [2], [5, 6, 7]], [[1, 3], [0, 4], [2], [5, 6, 7]], [[1, 3], [0], [4], [2, 5, 6, 7]], [[1], [3], [0, 4], [2, 5, 6, 7]], [[1, 3], [0, 4], [2, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch50.1

theorem checked51 : fastSearch 6 11 [3, 1, 2, 0, 5, 4, 6, 7] = out51 :=
  of_decide_eq_true checkedBatch50.2.1

theorem checked52 : fastSearch 6 11 [3, 1, 0, 5, 2, 4, 6, 7] = out52 :=
  of_decide_eq_true checkedBatch50.2.2.1

theorem checked53 : fastSearch 6 11 [1, 3, 5, 2, 0, 4, 6, 7] = out53 :=
  of_decide_eq_true checkedBatch50.2.2.2.1

theorem checked54 : fastSearch 6 11 [1, 3, 5, 2, 0, 6, 4, 7] = out54 :=
  of_decide_eq_true checkedBatch50.2.2.2.2

def out55 : List Schedule := []

def out56 : List Schedule := []

def out57 : List Schedule := []

def out58 : List Schedule := []

def out59 : List Schedule := []

private theorem checkedBatch55 :
    (decide (fastSearch 6 10 [5, 3, 1, 2, 0, 4, 7, 6] = out55) = true) ∧
    (decide (fastSearch 6 10 [3, 1, 5, 2, 4, 0, 7, 6] = out56) = true) ∧
    (decide (fastSearch 6 10 [1, 5, 3, 2, 4, 0, 7, 6] = out57) = true) ∧
    (decide (fastSearch 6 10 [3, 1, 5, 2, 0, 7, 4, 6] = out58) = true) ∧
    (decide (fastSearch 6 10 [1, 5, 3, 2, 0, 7, 4, 6] = out59) = true) := by decide +kernel

theorem checked55 : fastSearch 6 10 [5, 3, 1, 2, 0, 4, 7, 6] = out55 :=
  of_decide_eq_true checkedBatch55.1

theorem checked56 : fastSearch 6 10 [3, 1, 5, 2, 4, 0, 7, 6] = out56 :=
  of_decide_eq_true checkedBatch55.2.1

theorem checked57 : fastSearch 6 10 [1, 5, 3, 2, 4, 0, 7, 6] = out57 :=
  of_decide_eq_true checkedBatch55.2.2.1

theorem checked58 : fastSearch 6 10 [3, 1, 5, 2, 0, 7, 4, 6] = out58 :=
  of_decide_eq_true checkedBatch55.2.2.2.1

theorem checked59 : fastSearch 6 10 [1, 5, 3, 2, 0, 7, 4, 6] = out59 :=
  of_decide_eq_true checkedBatch55.2.2.2.2

end MarkedDeterminantCoverage6
