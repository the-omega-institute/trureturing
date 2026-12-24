/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction5
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction5.checked100
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out100 : List Schedule := []

def out101 : List Schedule := []

def out102 : List Schedule := []

def out104 : List Schedule := []

private theorem checkedBatch100 :
    (decide (fastSearch 2 10 [1, 5, 2, 3, 0, 6, 7, 4] = out100) = true) ∧
    (decide (fastSearch 2 10 [1, 5, 2, 0, 6, 3, 7, 4] = out101) = true) ∧
    (decide (fastSearch 2 10 [5, 1, 2, 6, 3, 0, 7, 4] = out102) = true) ∧
    (decide (fastNext 2 [1, 5, 2, 0, 3, 6, 4, 7] = [[[1, 5], [2], [0, 3], [6], [4], [7]],
      [[1, 5], [2], [0], [3, 6], [4], [7]],
      [[1], [5], [2], [0, 3, 6], [4], [7]],
      [[1, 5], [2], [0], [3], [6], [4, 7]],
      [[1], [5], [2], [0, 3], [6], [4, 7]],
      [[1], [5], [2], [0], [3, 6], [4, 7]],
      [[1, 5], [2], [0, 3, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 2 10 [1, 0, 2, 6, 5, 7, 3, 4] = out104) = true) := by decide +kernel

theorem checked100 : fastSearch 2 10 [1, 5, 2, 3, 0, 6, 7, 4] = out100 :=
  of_decide_eq_true checkedBatch100.1

theorem checked101 : fastSearch 2 10 [1, 5, 2, 0, 6, 3, 7, 4] = out101 :=
  of_decide_eq_true checkedBatch100.2.1

theorem checked102 : fastSearch 2 10 [5, 1, 2, 6, 3, 0, 7, 4] = out102 :=
  of_decide_eq_true checkedBatch100.2.2.1

theorem next103 : fastNext 2 [1, 5, 2, 0, 3, 6, 4, 7] = [[[1, 5], [2], [0, 3], [6], [4], [7]], [[1, 5], [2], [0], [3, 6], [4], [7]], [[1], [5], [2], [0, 3, 6], [4], [7]], [[1, 5], [2], [0], [3], [6], [4, 7]], [[1], [5], [2], [0, 3], [6], [4, 7]], [[1], [5], [2], [0], [3, 6], [4, 7]], [[1, 5], [2], [0, 3, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch100.2.2.2.1

theorem checked104 : fastSearch 2 10 [1, 0, 2, 6, 5, 7, 3, 4] = out104 :=
  of_decide_eq_true checkedBatch100.2.2.2.2

def out105 : List Schedule := [[[[1, 6], [5], [2], [0, 7], [3], [4]], [[6], [1], [5], [2, 7], [0, 3, 4]], [[6], [1, 5, 7], [2, 4], [3], [0]], [[6, 7], [5], [1, 4], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

def out107 : List Schedule := []

def out109 : List Schedule := []

private theorem checkedBatch105 :
    (decide (fastSearch 2 10 [1, 6, 5, 2, 0, 7, 3, 4] = out105) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 5, 6, 3, 7, 4] = [[[1], [0, 2, 5], [6], [3], [7], [4]],
      [[1], [0], [2], [5, 6], [3, 7], [4]],
      [[1], [0, 2, 5, 6], [3, 7], [4]]]) = true) ∧
    (decide (fastSearch 2 11 [1, 5, 2, 0, 6, 3, 7, 4] = out107) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 5, 3, 6, 4, 7] = [[[1], [0, 2, 5], [3], [6], [4], [7]],
      [[1], [0], [2], [5], [3, 6], [4, 7]],
      [[1], [0, 2, 5], [3, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 2 12 [1, 5, 3, 2, 0, 6, 4, 7] = out109) = true) := by decide +kernel

theorem checked105 : fastSearch 2 10 [1, 6, 5, 2, 0, 7, 3, 4] = out105 :=
  of_decide_eq_true checkedBatch105.1

theorem next106 : fastNext 2 [1, 0, 2, 5, 6, 3, 7, 4] = [[[1], [0, 2, 5], [6], [3], [7], [4]], [[1], [0], [2], [5, 6], [3, 7], [4]], [[1], [0, 2, 5, 6], [3, 7], [4]]] :=
  of_decide_eq_true checkedBatch105.2.1

theorem checked107 : fastSearch 2 11 [1, 5, 2, 0, 6, 3, 7, 4] = out107 :=
  of_decide_eq_true checkedBatch105.2.2.1

theorem next108 : fastNext 2 [1, 0, 2, 5, 3, 6, 4, 7] = [[[1], [0, 2, 5], [3], [6], [4], [7]], [[1], [0], [2], [5], [3, 6], [4, 7]], [[1], [0, 2, 5], [3, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch105.2.2.2.1

theorem checked109 : fastSearch 2 12 [1, 5, 3, 2, 0, 6, 4, 7] = out109 :=
  of_decide_eq_true checkedBatch105.2.2.2.2

def out110 : List Schedule := []

def out111 : List Schedule := []

def out112 : List Schedule := []

def out113 : List Schedule := []

def out114 : List Schedule := []

private theorem checkedBatch110 :
    (decide (fastSearch 2 10 [5, 1, 2, 3, 0, 4, 7, 6] = out110) = true) ∧
    (decide (fastSearch 2 10 [5, 1, 2, 0, 4, 3, 7, 6] = out111) = true) ∧
    (decide (fastSearch 2 10 [1, 5, 2, 4, 3, 0, 7, 6] = out112) = true) ∧
    (decide (fastSearch 2 10 [5, 1, 2, 0, 3, 7, 4, 6] = out113) = true) ∧
    (decide (fastSearch 2 10 [1, 5, 2, 3, 0, 7, 4, 6] = out114) = true) := by decide +kernel

theorem checked110 : fastSearch 2 10 [5, 1, 2, 3, 0, 4, 7, 6] = out110 :=
  of_decide_eq_true checkedBatch110.1

theorem checked111 : fastSearch 2 10 [5, 1, 2, 0, 4, 3, 7, 6] = out111 :=
  of_decide_eq_true checkedBatch110.2.1

theorem checked112 : fastSearch 2 10 [1, 5, 2, 4, 3, 0, 7, 6] = out112 :=
  of_decide_eq_true checkedBatch110.2.2.1

theorem checked113 : fastSearch 2 10 [5, 1, 2, 0, 3, 7, 4, 6] = out113 :=
  of_decide_eq_true checkedBatch110.2.2.2.1

theorem checked114 : fastSearch 2 10 [1, 5, 2, 3, 0, 7, 4, 6] = out114 :=
  of_decide_eq_true checkedBatch110.2.2.2.2

def out115 : List Schedule := []

def out117 : List Schedule := []

def out118 : List Schedule := []

def out119 : List Schedule := []

private theorem checkedBatch115 :
    (decide (fastSearch 2 10 [1, 5, 2, 0, 7, 4, 3, 6] = out115) = true) ∧
    (decide (fastNext 2 [1, 5, 2, 0, 3, 4, 7, 6] = [[[1, 5], [2], [0, 3], [4], [7], [6]],
      [[1, 5], [2], [0], [3, 4], [7], [6]],
      [[1], [5], [2], [0, 3, 4], [7], [6]],
      [[1, 5], [2], [0], [3], [4, 7], [6]],
      [[1], [5], [2], [0, 3], [4, 7], [6]],
      [[1], [5], [2], [0], [3, 4, 7], [6]]]) = true) ∧
    (decide (fastSearch 2 11 [1, 0, 2, 5, 7, 4, 3, 6] = out117) = true) ∧
    (decide (fastSearch 2 11 [1, 2, 0, 5, 7, 4, 3, 6] = out118) = true) ∧
    (decide (fastSearch 2 11 [1, 0, 5, 2, 7, 4, 3, 6] = out119) = true) := by decide +kernel

theorem checked115 : fastSearch 2 10 [1, 5, 2, 0, 7, 4, 3, 6] = out115 :=
  of_decide_eq_true checkedBatch115.1

theorem next116 : fastNext 2 [1, 5, 2, 0, 3, 4, 7, 6] = [[[1, 5], [2], [0, 3], [4], [7], [6]], [[1, 5], [2], [0], [3, 4], [7], [6]], [[1], [5], [2], [0, 3, 4], [7], [6]], [[1, 5], [2], [0], [3], [4, 7], [6]], [[1], [5], [2], [0, 3], [4, 7], [6]], [[1], [5], [2], [0], [3, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch115.2.1

theorem checked117 : fastSearch 2 11 [1, 0, 2, 5, 7, 4, 3, 6] = out117 :=
  of_decide_eq_true checkedBatch115.2.2.1

theorem checked118 : fastSearch 2 11 [1, 2, 0, 5, 7, 4, 3, 6] = out118 :=
  of_decide_eq_true checkedBatch115.2.2.2.1

theorem checked119 : fastSearch 2 11 [1, 0, 5, 2, 7, 4, 3, 6] = out119 :=
  of_decide_eq_true checkedBatch115.2.2.2.2

end MarkedDeterminantCoverage2
