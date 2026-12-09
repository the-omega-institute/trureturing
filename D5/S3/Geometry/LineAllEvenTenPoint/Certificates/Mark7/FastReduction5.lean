/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction5
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction5.checked100
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out100 : List Schedule := []

def out101 : List Schedule := []

def out102 : List Schedule := []

def out103 : List Schedule := []

def out104 : List Schedule := []

private theorem checkedBatch100 :
    (decide (fastSearch 7 11 [3, 1, 0, 4, 2, 6, 5, 7] = out100) = true) ∧
    (decide (fastSearch 7 10 [4, 3, 1, 0, 2, 6, 5, 7] = out101) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 3, 2, 0, 6, 5, 7] = out102) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 4, 0, 6, 2, 5, 7] = out103) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 3, 0, 6, 2, 5, 7] = out104) = true) := by decide +kernel

theorem checked100 : fastSearch 7 11 [3, 1, 0, 4, 2, 6, 5, 7] = out100 :=
  of_decide_eq_true checkedBatch100.1

theorem checked101 : fastSearch 7 10 [4, 3, 1, 0, 2, 6, 5, 7] = out101 :=
  of_decide_eq_true checkedBatch100.2.1

theorem checked102 : fastSearch 7 10 [1, 4, 3, 2, 0, 6, 5, 7] = out102 :=
  of_decide_eq_true checkedBatch100.2.2.1

theorem checked103 : fastSearch 7 10 [3, 1, 4, 0, 6, 2, 5, 7] = out103 :=
  of_decide_eq_true checkedBatch100.2.2.2.1

theorem checked104 : fastSearch 7 10 [1, 4, 3, 0, 6, 2, 5, 7] = out104 :=
  of_decide_eq_true checkedBatch100.2.2.2.2

def out105 : List Schedule := []

def out106 : List Schedule := []

def out107 : List Schedule := []

def out108 : List Schedule := []

def out109 : List Schedule := []

private theorem checkedBatch105 :
    (decide (fastSearch 7 10 [1, 3, 4, 6, 2, 0, 5, 7] = out105) = true) ∧
    (decide (fastSearch 7 10 [4, 3, 1, 6, 2, 0, 5, 7] = out106) = true) ∧
    (decide (fastSearch 7 10 [4, 3, 1, 0, 2, 6, 7, 5] = out107) = true) ∧
    (decide (fastSearch 7 10 [1, 3, 4, 6, 2, 0, 7, 5] = out108) = true) ∧
    (decide (fastSearch 7 10 [4, 3, 1, 6, 2, 0, 7, 5] = out109) = true) := by decide +kernel

theorem checked105 : fastSearch 7 10 [1, 3, 4, 6, 2, 0, 5, 7] = out105 :=
  of_decide_eq_true checkedBatch105.1

theorem checked106 : fastSearch 7 10 [4, 3, 1, 6, 2, 0, 5, 7] = out106 :=
  of_decide_eq_true checkedBatch105.2.1

theorem checked107 : fastSearch 7 10 [4, 3, 1, 0, 2, 6, 7, 5] = out107 :=
  of_decide_eq_true checkedBatch105.2.2.1

theorem checked108 : fastSearch 7 10 [1, 3, 4, 6, 2, 0, 7, 5] = out108 :=
  of_decide_eq_true checkedBatch105.2.2.2.1

theorem checked109 : fastSearch 7 10 [4, 3, 1, 6, 2, 0, 7, 5] = out109 :=
  of_decide_eq_true checkedBatch105.2.2.2.2

def out111 : List Schedule := []

def out112 : List Schedule := []

def out113 : List Schedule := []

def out114 : List Schedule := []

private theorem checkedBatch110 :
    (decide (fastNext 7 [1, 3, 4, 0, 2, 6, 5, 7] = [[[1, 3, 4], [0], [2], [6], [5], [7]],
      [[1, 3], [4], [0, 2], [6], [5], [7]],
      [[1], [3, 4], [0, 2], [6], [5], [7]],
      [[1, 3], [4], [0], [2, 6], [5], [7]],
      [[1], [3, 4], [0], [2, 6], [5], [7]],
      [[1], [3], [4], [0, 2, 6], [5], [7]],
      [[1, 3, 4], [0, 2, 6], [5], [7]],
      [[1, 3, 4], [0], [2], [6], [5, 7]],
      [[1], [3], [4], [0, 2, 6], [5, 7]],
      [[1, 3, 4], [0, 2, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [1, 3, 0, 4, 6, 5, 2, 7] = out111) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 4, 0, 6, 5, 2, 7] = out112) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 4, 0, 5, 2, 7, 6] = out113) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 4, 0, 2, 7, 6, 5] = out114) = true) := by decide +kernel

theorem next110 : fastNext 7 [1, 3, 4, 0, 2, 6, 5, 7] = [[[1, 3, 4], [0], [2], [6], [5], [7]], [[1, 3], [4], [0, 2], [6], [5], [7]], [[1], [3, 4], [0, 2], [6], [5], [7]], [[1, 3], [4], [0], [2, 6], [5], [7]], [[1], [3, 4], [0], [2, 6], [5], [7]], [[1], [3], [4], [0, 2, 6], [5], [7]], [[1, 3, 4], [0, 2, 6], [5], [7]], [[1, 3, 4], [0], [2], [6], [5, 7]], [[1], [3], [4], [0, 2, 6], [5, 7]], [[1, 3, 4], [0, 2, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch110.1

theorem checked111 : fastSearch 7 11 [1, 3, 0, 4, 6, 5, 2, 7] = out111 :=
  of_decide_eq_true checkedBatch110.2.1

theorem checked112 : fastSearch 7 11 [3, 1, 4, 0, 6, 5, 2, 7] = out112 :=
  of_decide_eq_true checkedBatch110.2.2.1

theorem checked113 : fastSearch 7 11 [3, 1, 4, 0, 5, 2, 7, 6] = out113 :=
  of_decide_eq_true checkedBatch110.2.2.2.1

theorem checked114 : fastSearch 7 11 [3, 1, 4, 0, 2, 7, 6, 5] = out114 :=
  of_decide_eq_true checkedBatch110.2.2.2.2

def out115 : List Schedule := []

def out116 : List Schedule := []

def out117 : List Schedule := []

def out119 : List Schedule := []

private theorem checkedBatch115 :
    (decide (fastSearch 7 11 [3, 1, 0, 4, 7, 6, 5, 2] = out115) = true) ∧
    (decide (fastSearch 7 11 [1, 3, 4, 0, 7, 6, 5, 2] = out116) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 4, 0, 7, 6, 5, 2] = out117) = true) ∧
    (decide (fastNext 7 [1, 3, 0, 4, 2, 5, 6, 7] = [[[1, 3], [0, 4], [2], [5], [6], [7]],
      [[1, 3], [0], [4], [2, 5], [6], [7]],
      [[1], [3], [0, 4], [2, 5], [6], [7]],
      [[1, 3], [0], [4], [2], [5, 6], [7]],
      [[1], [3], [0, 4], [2], [5, 6], [7]],
      [[1], [3], [0], [4], [2, 5, 6], [7]],
      [[1, 3], [0, 4], [2, 5, 6], [7]],
      [[1, 3], [0, 4], [2, 5], [6, 7]],
      [[1, 3], [0, 4], [2], [5, 6, 7]],
      [[1, 3], [0], [4], [2, 5, 6, 7]],
      [[1], [3], [0, 4], [2, 5, 6, 7]],
      [[1, 3], [0, 4], [2, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 2, 0, 5, 4, 6, 7] = out119) = true) := by decide +kernel

theorem checked115 : fastSearch 7 11 [3, 1, 0, 4, 7, 6, 5, 2] = out115 :=
  of_decide_eq_true checkedBatch115.1

theorem checked116 : fastSearch 7 11 [1, 3, 4, 0, 7, 6, 5, 2] = out116 :=
  of_decide_eq_true checkedBatch115.2.1

theorem checked117 : fastSearch 7 11 [3, 1, 4, 0, 7, 6, 5, 2] = out117 :=
  of_decide_eq_true checkedBatch115.2.2.1

theorem next118 : fastNext 7 [1, 3, 0, 4, 2, 5, 6, 7] = [[[1, 3], [0, 4], [2], [5], [6], [7]], [[1, 3], [0], [4], [2, 5], [6], [7]], [[1], [3], [0, 4], [2, 5], [6], [7]], [[1, 3], [0], [4], [2], [5, 6], [7]], [[1], [3], [0, 4], [2], [5, 6], [7]], [[1], [3], [0], [4], [2, 5, 6], [7]], [[1, 3], [0, 4], [2, 5, 6], [7]], [[1, 3], [0, 4], [2, 5], [6, 7]], [[1, 3], [0, 4], [2], [5, 6, 7]], [[1, 3], [0], [4], [2, 5, 6, 7]], [[1], [3], [0, 4], [2, 5, 6, 7]], [[1, 3], [0, 4], [2, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch115.2.2.2.1

theorem checked119 : fastSearch 7 11 [3, 1, 2, 0, 5, 4, 6, 7] = out119 :=
  of_decide_eq_true checkedBatch115.2.2.2.2

end MarkedDeterminantCoverage7
