/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction5
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction5.checked100
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out100 : List Schedule := []

def out101 : List Schedule := []

def out102 : List Schedule := []

def out103 : List Schedule := []

def out104 : List Schedule := []

private theorem checkedBatch100 :
    (decide (fastSearch 0 10 [0, 2, 4, 5, 7, 3, 1, 6] = out100) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 4, 5, 7, 3, 1, 6] = out101) = true) ∧
    (decide (fastSearch 0 10 [4, 2, 0, 5, 7, 3, 1, 6] = out102) = true) ∧
    (decide (fastSearch 0 10 [0, 5, 4, 2, 7, 3, 1, 6] = out103) = true) ∧
    (decide (fastSearch 0 10 [5, 4, 2, 0, 7, 3, 1, 6] = out104) = true) := by decide +kernel

theorem checked100 : fastSearch 0 10 [0, 2, 4, 5, 7, 3, 1, 6] = out100 :=
  of_decide_eq_true checkedBatch100.1

theorem checked101 : fastSearch 0 10 [2, 0, 4, 5, 7, 3, 1, 6] = out101 :=
  of_decide_eq_true checkedBatch100.2.1

theorem checked102 : fastSearch 0 10 [4, 2, 0, 5, 7, 3, 1, 6] = out102 :=
  of_decide_eq_true checkedBatch100.2.2.1

theorem checked103 : fastSearch 0 10 [0, 5, 4, 2, 7, 3, 1, 6] = out103 :=
  of_decide_eq_true checkedBatch100.2.2.2.1

theorem checked104 : fastSearch 0 10 [5, 4, 2, 0, 7, 3, 1, 6] = out104 :=
  of_decide_eq_true checkedBatch100.2.2.2.2

def out106 : List Schedule := []

def out107 : List Schedule := []

def out108 : List Schedule := []

def out109 : List Schedule := []

private theorem checkedBatch105 :
    (decide (fastNext 0 [0, 2, 4, 5, 1, 3, 7, 6] = [[[0], [2, 4, 5], [1], [3], [7], [6]],
      [[0], [2, 4], [5], [1, 3], [7], [6]],
      [[0], [2], [4, 5], [1, 3], [7], [6]],
      [[0, 2, 4, 5], [1, 3], [7], [6]],
      [[0], [2, 4], [5], [1], [3, 7], [6]],
      [[0], [2], [4, 5], [1], [3, 7], [6]],
      [[0, 2, 4, 5], [1], [3, 7], [6]],
      [[0], [2], [4], [5], [1, 3, 7], [6]],
      [[0, 2], [4], [5], [1, 3, 7], [6]],
      [[0, 2, 4], [5], [1, 3, 7], [6]],
      [[0], [2, 4, 5], [1, 3, 7], [6]],
      [[0, 2, 4, 5], [1, 3, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 11 [4, 2, 0, 5, 1, 3, 7, 6] = out106) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 4, 1, 5, 7, 6, 3] = out107) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 4, 1, 5, 7, 6, 3] = out108) = true) ∧
    (decide (fastSearch 0 11 [4, 2, 0, 1, 5, 7, 6, 3] = out109) = true) := by decide +kernel

theorem next105 : fastNext 0 [0, 2, 4, 5, 1, 3, 7, 6] = [[[0], [2, 4, 5], [1], [3], [7], [6]], [[0], [2, 4], [5], [1, 3], [7], [6]], [[0], [2], [4, 5], [1, 3], [7], [6]], [[0, 2, 4, 5], [1, 3], [7], [6]], [[0], [2, 4], [5], [1], [3, 7], [6]], [[0], [2], [4, 5], [1], [3, 7], [6]], [[0, 2, 4, 5], [1], [3, 7], [6]], [[0], [2], [4], [5], [1, 3, 7], [6]], [[0, 2], [4], [5], [1, 3, 7], [6]], [[0, 2, 4], [5], [1, 3, 7], [6]], [[0], [2, 4, 5], [1, 3, 7], [6]], [[0, 2, 4, 5], [1, 3, 7], [6]]] :=
  of_decide_eq_true checkedBatch105.1

theorem checked106 : fastSearch 0 11 [4, 2, 0, 5, 1, 3, 7, 6] = out106 :=
  of_decide_eq_true checkedBatch105.2.1

theorem checked107 : fastSearch 0 11 [0, 2, 4, 1, 5, 7, 6, 3] = out107 :=
  of_decide_eq_true checkedBatch105.2.2.1

theorem checked108 : fastSearch 0 11 [2, 0, 4, 1, 5, 7, 6, 3] = out108 :=
  of_decide_eq_true checkedBatch105.2.2.2.1

theorem checked109 : fastSearch 0 11 [4, 2, 0, 1, 5, 7, 6, 3] = out109 :=
  of_decide_eq_true checkedBatch105.2.2.2.2

def out110 : List Schedule := []

def out111 : List Schedule := []

def out113 : List Schedule := []

def out114 : List Schedule := []

private theorem checkedBatch110 :
    (decide (fastSearch 0 11 [0, 4, 2, 5, 1, 7, 6, 3] = out110) = true) ∧
    (decide (fastSearch 0 11 [4, 2, 0, 5, 1, 7, 6, 3] = out111) = true) ∧
    (decide (fastNext 0 [0, 2, 4, 1, 5, 3, 6, 7] = [[[0], [2, 4], [1, 5], [3], [6], [7]],
      [[0], [2, 4], [1], [5], [3, 6], [7]],
      [[0], [2], [4], [1, 5], [3, 6], [7]],
      [[0, 2, 4], [1, 5], [3, 6], [7]],
      [[0], [2, 4], [1], [5], [3], [6, 7]],
      [[0], [2], [4], [1, 5], [3], [6, 7]],
      [[0, 2, 4], [1, 5], [3], [6, 7]],
      [[0], [2], [4], [1], [5], [3, 6, 7]],
      [[0, 2], [4], [1], [5], [3, 6, 7]],
      [[0, 2, 4], [1], [5], [3, 6, 7]],
      [[0], [2, 4], [1, 5], [3, 6, 7]],
      [[0, 2, 4], [1, 5], [3, 6, 7]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 2, 3, 1, 6, 5, 7] = out113) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 2, 6, 1, 5, 3, 7] = out114) = true) := by decide +kernel

theorem checked110 : fastSearch 0 11 [0, 4, 2, 5, 1, 7, 6, 3] = out110 :=
  of_decide_eq_true checkedBatch110.1

theorem checked111 : fastSearch 0 11 [4, 2, 0, 5, 1, 7, 6, 3] = out111 :=
  of_decide_eq_true checkedBatch110.2.1

theorem next112 : fastNext 0 [0, 2, 4, 1, 5, 3, 6, 7] = [[[0], [2, 4], [1, 5], [3], [6], [7]], [[0], [2, 4], [1], [5], [3, 6], [7]], [[0], [2], [4], [1, 5], [3, 6], [7]], [[0, 2, 4], [1, 5], [3, 6], [7]], [[0], [2, 4], [1], [5], [3], [6, 7]], [[0], [2], [4], [1, 5], [3], [6, 7]], [[0, 2, 4], [1, 5], [3], [6, 7]], [[0], [2], [4], [1], [5], [3, 6, 7]], [[0, 2], [4], [1], [5], [3, 6, 7]], [[0, 2, 4], [1], [5], [3, 6, 7]], [[0], [2, 4], [1, 5], [3, 6, 7]], [[0, 2, 4], [1, 5], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch110.2.2.1

theorem checked113 : fastSearch 0 11 [0, 4, 2, 3, 1, 6, 5, 7] = out113 :=
  of_decide_eq_true checkedBatch110.2.2.2.1

theorem checked114 : fastSearch 0 10 [0, 4, 2, 6, 1, 5, 3, 7] = out114 :=
  of_decide_eq_true checkedBatch110.2.2.2.2

def out115 : List Schedule := []

def out116 : List Schedule := []

def out117 : List Schedule := []

def out119 : List Schedule := []

private theorem checkedBatch115 :
    (decide (fastSearch 0 10 [0, 4, 2, 6, 1, 3, 7, 5] = out115) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 2, 1, 6, 7, 5, 3] = out116) = true) ∧
    (decide (fastSearch 0 10 [4, 0, 2, 1, 6, 7, 5, 3] = out117) = true) ∧
    (decide (fastNext 0 [0, 4, 2, 1, 6, 3, 5, 7] = [[[0], [4], [2], [1, 6], [3, 5], [7]],
      [[0], [4], [2], [1, 6], [3], [5, 7]],
      [[0], [4], [2], [1], [6], [3, 5, 7]],
      [[0, 4], [2], [1], [6], [3, 5, 7]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 4, 2, 3, 1, 5, 7] = out119) = true) := by decide +kernel

theorem checked115 : fastSearch 0 10 [0, 4, 2, 6, 1, 3, 7, 5] = out115 :=
  of_decide_eq_true checkedBatch115.1

theorem checked116 : fastSearch 0 10 [0, 4, 2, 1, 6, 7, 5, 3] = out116 :=
  of_decide_eq_true checkedBatch115.2.1

theorem checked117 : fastSearch 0 10 [4, 0, 2, 1, 6, 7, 5, 3] = out117 :=
  of_decide_eq_true checkedBatch115.2.2.1

theorem next118 : fastNext 0 [0, 4, 2, 1, 6, 3, 5, 7] = [[[0], [4], [2], [1, 6], [3, 5], [7]], [[0], [4], [2], [1, 6], [3], [5, 7]], [[0], [4], [2], [1], [6], [3, 5, 7]], [[0, 4], [2], [1], [6], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch115.2.2.2.1

theorem checked119 : fastSearch 0 10 [0, 6, 4, 2, 3, 1, 5, 7] = out119 :=
  of_decide_eq_true checkedBatch115.2.2.2.2

end MarkedDeterminantCoverage0
