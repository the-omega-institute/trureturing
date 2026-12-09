/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction2
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction2.checked40
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out40 : List Schedule := []

def out41 : List Schedule := []

def out43 : List Schedule := []

def out44 : List Schedule := []

private theorem checkedBatch40 :
    (decide (fastSearch 0 12 [0, 3, 2, 7, 6, 5, 4, 1] = out40) = true) ∧
    (decide (fastSearch 0 12 [3, 0, 2, 7, 6, 5, 4, 1] = out41) = true) ∧
    (decide (fastNext 0 [0, 3, 2, 1, 4, 5, 6, 7] = [[[0], [3], [2], [1, 4, 5], [6], [7]],
      [[0, 3], [2], [1, 4, 5], [6], [7]],
      [[0], [3], [2], [1, 4], [5, 6], [7]],
      [[0], [3], [2], [1], [4, 5, 6], [7]],
      [[0, 3], [2], [1], [4, 5, 6], [7]],
      [[0, 3], [2], [1, 4, 5, 6], [7]],
      [[0], [3], [2], [1, 4], [5], [6, 7]],
      [[0], [3], [2], [1], [4, 5], [6, 7]],
      [[0], [3], [2], [1], [4], [5, 6, 7]],
      [[0, 3], [2], [1], [4], [5, 6, 7]],
      [[0, 3], [2], [1], [4, 5, 6, 7]],
      [[0], [3], [2], [1, 4, 5, 6, 7]],
      [[0, 3], [2], [1, 4, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 5, 2, 3, 1, 6, 7] = out43) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 5, 2, 1, 6, 3, 7] = out44) = true) := by decide +kernel

theorem checked40 : fastSearch 0 12 [0, 3, 2, 7, 6, 5, 4, 1] = out40 :=
  of_decide_eq_true checkedBatch40.1

theorem checked41 : fastSearch 0 12 [3, 0, 2, 7, 6, 5, 4, 1] = out41 :=
  of_decide_eq_true checkedBatch40.2.1

theorem next42 : fastNext 0 [0, 3, 2, 1, 4, 5, 6, 7] = [[[0], [3], [2], [1, 4, 5], [6], [7]], [[0, 3], [2], [1, 4, 5], [6], [7]], [[0], [3], [2], [1, 4], [5, 6], [7]], [[0], [3], [2], [1], [4, 5, 6], [7]], [[0, 3], [2], [1], [4, 5, 6], [7]], [[0, 3], [2], [1, 4, 5, 6], [7]], [[0], [3], [2], [1, 4], [5], [6, 7]], [[0], [3], [2], [1], [4, 5], [6, 7]], [[0], [3], [2], [1], [4], [5, 6, 7]], [[0, 3], [2], [1], [4], [5, 6, 7]], [[0, 3], [2], [1], [4, 5, 6, 7]], [[0], [3], [2], [1, 4, 5, 6, 7]], [[0, 3], [2], [1, 4, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch40.2.2.1

theorem checked43 : fastSearch 0 10 [0, 4, 5, 2, 3, 1, 6, 7] = out43 :=
  of_decide_eq_true checkedBatch40.2.2.2.1

theorem checked44 : fastSearch 0 10 [0, 4, 5, 2, 1, 6, 3, 7] = out44 :=
  of_decide_eq_true checkedBatch40.2.2.2.2

def out45 : List Schedule := []

def out46 : List Schedule := []

def out47 : List Schedule := []

def out48 : List Schedule := []

def out49 : List Schedule := []

private theorem checkedBatch45 :
    (decide (fastSearch 0 10 [0, 4, 2, 5, 6, 3, 1, 7] = out45) = true) ∧
    (decide (fastSearch 0 10 [4, 0, 2, 5, 6, 3, 1, 7] = out46) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 5, 2, 1, 3, 7, 6] = out47) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 2, 5, 3, 1, 7, 6] = out48) = true) ∧
    (decide (fastSearch 0 10 [4, 0, 5, 2, 3, 1, 7, 6] = out49) = true) := by decide +kernel

theorem checked45 : fastSearch 0 10 [0, 4, 2, 5, 6, 3, 1, 7] = out45 :=
  of_decide_eq_true checkedBatch45.1

theorem checked46 : fastSearch 0 10 [4, 0, 2, 5, 6, 3, 1, 7] = out46 :=
  of_decide_eq_true checkedBatch45.2.1

theorem checked47 : fastSearch 0 10 [0, 4, 5, 2, 1, 3, 7, 6] = out47 :=
  of_decide_eq_true checkedBatch45.2.2.1

theorem checked48 : fastSearch 0 10 [0, 4, 2, 5, 3, 1, 7, 6] = out48 :=
  of_decide_eq_true checkedBatch45.2.2.2.1

theorem checked49 : fastSearch 0 10 [4, 0, 5, 2, 3, 1, 7, 6] = out49 :=
  of_decide_eq_true checkedBatch45.2.2.2.2

def out50 : List Schedule := []

def out51 : List Schedule := []

def out52 : List Schedule := []

def out53 : List Schedule := []

private theorem checkedBatch50 :
    (decide (fastSearch 0 10 [0, 4, 2, 5, 1, 7, 6, 3] = out50) = true) ∧
    (decide (fastSearch 0 10 [4, 0, 2, 5, 1, 7, 6, 3] = out51) = true) ∧
    (decide (fastSearch 0 10 [4, 0, 2, 5, 7, 6, 3, 1] = out52) = true) ∧
    (decide (fastSearch 0 10 [4, 0, 5, 2, 7, 6, 3, 1] = out53) = true) ∧
    (decide (fastNext 0 [0, 4, 2, 5, 1, 3, 6, 7] = [[[0], [4], [2, 5], [1, 3], [6], [7]],
      [[0], [4], [2, 5], [1], [3, 6], [7]],
      [[0], [4], [2], [5], [1, 3, 6], [7]],
      [[0, 4], [2], [5], [1, 3, 6], [7]],
      [[0], [4], [2, 5], [1], [3], [6, 7]],
      [[0], [4], [2], [5], [1, 3], [6, 7]],
      [[0, 4], [2, 5], [1, 3], [6, 7]],
      [[0], [4], [2], [5], [1], [3, 6, 7]],
      [[0, 4], [2], [5], [1], [3, 6, 7]],
      [[0, 4], [2], [5], [1, 3, 6, 7]],
      [[0, 4], [2, 5], [1, 3, 6, 7]]]) = true) := by decide +kernel

theorem checked50 : fastSearch 0 10 [0, 4, 2, 5, 1, 7, 6, 3] = out50 :=
  of_decide_eq_true checkedBatch50.1

theorem checked51 : fastSearch 0 10 [4, 0, 2, 5, 1, 7, 6, 3] = out51 :=
  of_decide_eq_true checkedBatch50.2.1

theorem checked52 : fastSearch 0 10 [4, 0, 2, 5, 7, 6, 3, 1] = out52 :=
  of_decide_eq_true checkedBatch50.2.2.1

theorem checked53 : fastSearch 0 10 [4, 0, 5, 2, 7, 6, 3, 1] = out53 :=
  of_decide_eq_true checkedBatch50.2.2.2.1

theorem next54 : fastNext 0 [0, 4, 2, 5, 1, 3, 6, 7] = [[[0], [4], [2, 5], [1, 3], [6], [7]], [[0], [4], [2, 5], [1], [3, 6], [7]], [[0], [4], [2], [5], [1, 3, 6], [7]], [[0, 4], [2], [5], [1, 3, 6], [7]], [[0], [4], [2, 5], [1], [3], [6, 7]], [[0], [4], [2], [5], [1, 3], [6, 7]], [[0, 4], [2, 5], [1, 3], [6, 7]], [[0], [4], [2], [5], [1], [3, 6, 7]], [[0, 4], [2], [5], [1], [3, 6, 7]], [[0, 4], [2], [5], [1, 3, 6, 7]], [[0, 4], [2, 5], [1, 3, 6, 7]]] :=
  of_decide_eq_true checkedBatch50.2.2.2.2

def out55 : List Schedule := []

def out56 : List Schedule := []

def out57 : List Schedule := []

def out58 : List Schedule := []

private theorem checkedBatch55 :
    (decide (fastSearch 0 10 [0, 4, 2, 6, 5, 1, 3, 7] = out55) = true) ∧
    (decide (fastSearch 0 10 [4, 0, 2, 6, 5, 1, 3, 7] = out56) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 2, 5, 1, 6, 7, 3] = out57) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 2, 1, 6, 5, 7, 3] = out58) = true) ∧
    (decide (fastNext 0 [0, 4, 2, 1, 5, 6, 3, 7] = [[[0], [4], [2], [1, 5, 6], [3], [7]],
      [[0, 4], [2], [1, 5, 6], [3], [7]],
      [[0], [4], [2], [1, 5], [6], [3, 7]],
      [[0], [4], [2], [1], [5, 6], [3, 7]]]) = true) := by decide +kernel

theorem checked55 : fastSearch 0 10 [0, 4, 2, 6, 5, 1, 3, 7] = out55 :=
  of_decide_eq_true checkedBatch55.1

theorem checked56 : fastSearch 0 10 [4, 0, 2, 6, 5, 1, 3, 7] = out56 :=
  of_decide_eq_true checkedBatch55.2.1

theorem checked57 : fastSearch 0 10 [0, 4, 2, 5, 1, 6, 7, 3] = out57 :=
  of_decide_eq_true checkedBatch55.2.2.1

theorem checked58 : fastSearch 0 10 [0, 4, 2, 1, 6, 5, 7, 3] = out58 :=
  of_decide_eq_true checkedBatch55.2.2.2.1

theorem next59 : fastNext 0 [0, 4, 2, 1, 5, 6, 3, 7] = [[[0], [4], [2], [1, 5, 6], [3], [7]], [[0, 4], [2], [1, 5, 6], [3], [7]], [[0], [4], [2], [1, 5], [6], [3, 7]], [[0], [4], [2], [1], [5, 6], [3, 7]]] :=
  of_decide_eq_true checkedBatch55.2.2.2.2

end MarkedDeterminantCoverage0
