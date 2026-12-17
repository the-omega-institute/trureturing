/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction5
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction5.checked100
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out100 : List Schedule := []

def out102 : List Schedule := []

def out103 : List Schedule := []

def out104 : List Schedule := []

private theorem checkedBatch100 :
    (decide (fastSearch 1 10 [6, 5, 3, 1, 0, 7, 2, 4] = out100) = true) ∧
    (decide (fastNext 1 [0, 1, 3, 5, 6, 2, 7, 4] = [[[0, 1, 3], [5], [6], [2], [7], [4]],
      [[0], [1], [3, 5, 6], [2], [7], [4]],
      [[0, 1], [3, 5, 6], [2], [7], [4]],
      [[0, 1, 3, 5, 6], [2], [7], [4]],
      [[0], [1], [3, 5], [6], [2, 7], [4]],
      [[0, 1, 3, 5], [6], [2, 7], [4]],
      [[0], [1], [3], [5, 6], [2, 7], [4]],
      [[0, 1, 3], [5, 6], [2, 7], [4]],
      [[0], [1, 3, 5, 6], [2, 7], [4]],
      [[0, 1, 3, 5, 6], [2, 7], [4]]]) = true) ∧
    (decide (fastSearch 1 11 [3, 1, 0, 5, 6, 2, 7, 4] = out102) = true) ∧
    (decide (fastSearch 1 10 [1, 5, 0, 6, 3, 2, 7, 4] = out103) = true) ∧
    (decide (fastSearch 1 10 [1, 5, 0, 3, 6, 7, 2, 4] = out104) = true) := by decide +kernel

theorem checked100 : fastSearch 1 10 [6, 5, 3, 1, 0, 7, 2, 4] = out100 :=
  of_decide_eq_true checkedBatch100.1

theorem next101 : fastNext 1 [0, 1, 3, 5, 6, 2, 7, 4] = [[[0, 1, 3], [5], [6], [2], [7], [4]], [[0], [1], [3, 5, 6], [2], [7], [4]], [[0, 1], [3, 5, 6], [2], [7], [4]], [[0, 1, 3, 5, 6], [2], [7], [4]], [[0], [1], [3, 5], [6], [2, 7], [4]], [[0, 1, 3, 5], [6], [2, 7], [4]], [[0], [1], [3], [5, 6], [2, 7], [4]], [[0, 1, 3], [5, 6], [2, 7], [4]], [[0], [1, 3, 5, 6], [2, 7], [4]], [[0, 1, 3, 5, 6], [2, 7], [4]]] :=
  of_decide_eq_true checkedBatch100.2.1

theorem checked102 : fastSearch 1 11 [3, 1, 0, 5, 6, 2, 7, 4] = out102 :=
  of_decide_eq_true checkedBatch100.2.2.1

theorem checked103 : fastSearch 1 10 [1, 5, 0, 6, 3, 2, 7, 4] = out103 :=
  of_decide_eq_true checkedBatch100.2.2.2.1

theorem checked104 : fastSearch 1 10 [1, 5, 0, 3, 6, 7, 2, 4] = out104 :=
  of_decide_eq_true checkedBatch100.2.2.2.2

def out105 : List Schedule := []

def out107 : List Schedule := []

def out108 : List Schedule := []

private theorem checkedBatch105 :
    (decide (fastSearch 1 10 [1, 0, 5, 6, 3, 7, 2, 4] = out105) = true) ∧
    (decide (fastNext 1 [1, 0, 5, 3, 6, 2, 7, 4] = [[[1], [0, 5], [3, 6], [2], [7], [4]],
      [[1], [0, 5], [3], [6], [2, 7], [4]],
      [[1], [0], [5], [3, 6], [2, 7], [4]]]) = true) ∧
    (decide (fastSearch 1 11 [0, 5, 3, 1, 6, 2, 7, 4] = out107) = true) ∧
    (decide (fastSearch 1 11 [5, 3, 1, 0, 6, 2, 7, 4] = out108) = true) ∧
    (decide (fastNext 1 [0, 1, 3, 5, 2, 6, 4, 7] = [[[0, 1, 3], [5], [2], [6], [4], [7]],
      [[0], [1], [3, 5], [2, 6], [4], [7]],
      [[0, 1, 3, 5], [2, 6], [4], [7]],
      [[0], [1], [3, 5], [2], [6], [4, 7]],
      [[0, 1, 3, 5], [2], [6], [4, 7]],
      [[0], [1], [3], [5], [2, 6], [4, 7]],
      [[0, 1, 3], [5], [2, 6], [4, 7]],
      [[0, 1], [3, 5], [2, 6], [4, 7]],
      [[0], [1, 3, 5], [2, 6], [4, 7]],
      [[0, 1, 3, 5], [2, 6], [4, 7]]]) = true) := by decide +kernel

theorem checked105 : fastSearch 1 10 [1, 0, 5, 6, 3, 7, 2, 4] = out105 :=
  of_decide_eq_true checkedBatch105.1

theorem next106 : fastNext 1 [1, 0, 5, 3, 6, 2, 7, 4] = [[[1], [0, 5], [3, 6], [2], [7], [4]], [[1], [0, 5], [3], [6], [2, 7], [4]], [[1], [0], [5], [3, 6], [2, 7], [4]]] :=
  of_decide_eq_true checkedBatch105.2.1

theorem checked107 : fastSearch 1 11 [0, 5, 3, 1, 6, 2, 7, 4] = out107 :=
  of_decide_eq_true checkedBatch105.2.2.1

theorem checked108 : fastSearch 1 11 [5, 3, 1, 0, 6, 2, 7, 4] = out108 :=
  of_decide_eq_true checkedBatch105.2.2.2.1

theorem next109 : fastNext 1 [0, 1, 3, 5, 2, 6, 4, 7] = [[[0, 1, 3], [5], [2], [6], [4], [7]], [[0], [1], [3, 5], [2, 6], [4], [7]], [[0, 1, 3, 5], [2, 6], [4], [7]], [[0], [1], [3, 5], [2], [6], [4, 7]], [[0, 1, 3, 5], [2], [6], [4, 7]], [[0], [1], [3], [5], [2, 6], [4, 7]], [[0, 1, 3], [5], [2, 6], [4, 7]], [[0, 1], [3, 5], [2, 6], [4, 7]], [[0], [1, 3, 5], [2, 6], [4, 7]], [[0, 1, 3, 5], [2, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch105.2.2.2.2

def out110 : List Schedule := []

def out111 : List Schedule := []

def out112 : List Schedule := []

def out113 : List Schedule := []

def out114 : List Schedule := []

private theorem checkedBatch110 :
    (decide (fastSearch 1 12 [3, 1, 0, 5, 2, 6, 4, 7] = out110) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 5, 3, 4, 2, 7, 6] = out111) = true) ∧
    (decide (fastSearch 1 11 [5, 3, 1, 0, 4, 2, 7, 6] = out112) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 5, 3, 2, 7, 4, 6] = out113) = true) ∧
    (decide (fastSearch 1 11 [5, 3, 1, 0, 2, 7, 4, 6] = out114) = true) := by decide +kernel

theorem checked110 : fastSearch 1 12 [3, 1, 0, 5, 2, 6, 4, 7] = out110 :=
  of_decide_eq_true checkedBatch110.1

theorem checked111 : fastSearch 1 11 [0, 1, 5, 3, 4, 2, 7, 6] = out111 :=
  of_decide_eq_true checkedBatch110.2.1

theorem checked112 : fastSearch 1 11 [5, 3, 1, 0, 4, 2, 7, 6] = out112 :=
  of_decide_eq_true checkedBatch110.2.2.1

theorem checked113 : fastSearch 1 11 [0, 1, 5, 3, 2, 7, 4, 6] = out113 :=
  of_decide_eq_true checkedBatch110.2.2.2.1

theorem checked114 : fastSearch 1 11 [5, 3, 1, 0, 2, 7, 4, 6] = out114 :=
  of_decide_eq_true checkedBatch110.2.2.2.2

def out115 : List Schedule := []

def out116 : List Schedule := []

def out117 : List Schedule := []

def out118 : List Schedule := []

def out119 : List Schedule := []

private theorem checkedBatch115 :
    (decide (fastSearch 1 11 [0, 1, 3, 5, 7, 4, 2, 6] = out115) = true) ∧
    (decide (fastSearch 1 11 [1, 0, 3, 5, 7, 4, 2, 6] = out116) = true) ∧
    (decide (fastSearch 1 11 [0, 3, 1, 5, 7, 4, 2, 6] = out117) = true) ∧
    (decide (fastSearch 1 11 [3, 1, 0, 5, 7, 4, 2, 6] = out118) = true) ∧
    (decide (fastSearch 1 11 [0, 5, 3, 1, 7, 4, 2, 6] = out119) = true) := by decide +kernel

theorem checked115 : fastSearch 1 11 [0, 1, 3, 5, 7, 4, 2, 6] = out115 :=
  of_decide_eq_true checkedBatch115.1

theorem checked116 : fastSearch 1 11 [1, 0, 3, 5, 7, 4, 2, 6] = out116 :=
  of_decide_eq_true checkedBatch115.2.1

theorem checked117 : fastSearch 1 11 [0, 3, 1, 5, 7, 4, 2, 6] = out117 :=
  of_decide_eq_true checkedBatch115.2.2.1

theorem checked118 : fastSearch 1 11 [3, 1, 0, 5, 7, 4, 2, 6] = out118 :=
  of_decide_eq_true checkedBatch115.2.2.2.1

theorem checked119 : fastSearch 1 11 [0, 5, 3, 1, 7, 4, 2, 6] = out119 :=
  of_decide_eq_true checkedBatch115.2.2.2.2

end MarkedDeterminantCoverage1
