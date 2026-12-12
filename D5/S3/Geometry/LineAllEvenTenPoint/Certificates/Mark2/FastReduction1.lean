/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction1
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction1.checked20
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out20 : List Schedule := []

def out21 : List Schedule := []

def out22 : List Schedule := []

def out23 : List Schedule := []

def out24 : List Schedule := []

private theorem checkedBatch20 :
    (decide (fastSearch 2 12 [0, 3, 2, 5, 4, 1, 6, 7] = out20) = true) ∧
    (decide (fastSearch 2 11 [3, 0, 2, 6, 4, 1, 5, 7] = out21) = true) ∧
    (decide (fastSearch 2 11 [3, 2, 0, 6, 4, 1, 5, 7] = out22) = true) ∧
    (decide (fastSearch 2 11 [3, 0, 2, 4, 1, 6, 7, 5] = out23) = true) ∧
    (decide (fastSearch 2 11 [3, 0, 2, 1, 6, 4, 7, 5] = out24) = true) := by decide +kernel

theorem checked20 : fastSearch 2 12 [0, 3, 2, 5, 4, 1, 6, 7] = out20 :=
  of_decide_eq_true checkedBatch20.1

theorem checked21 : fastSearch 2 11 [3, 0, 2, 6, 4, 1, 5, 7] = out21 :=
  of_decide_eq_true checkedBatch20.2.1

theorem checked22 : fastSearch 2 11 [3, 2, 0, 6, 4, 1, 5, 7] = out22 :=
  of_decide_eq_true checkedBatch20.2.2.1

theorem checked23 : fastSearch 2 11 [3, 0, 2, 4, 1, 6, 7, 5] = out23 :=
  of_decide_eq_true checkedBatch20.2.2.2.1

theorem checked24 : fastSearch 2 11 [3, 0, 2, 1, 6, 4, 7, 5] = out24 :=
  of_decide_eq_true checkedBatch20.2.2.2.2

def out26 : List Schedule := []

def out27 : List Schedule := []

def out28 : List Schedule := []

private theorem checkedBatch25 :
    (decide (fastNext 2 [3, 0, 2, 1, 4, 6, 5, 7] = [[[3], [0], [2], [1, 4, 6], [5], [7]],
      [[3], [0, 2], [1, 4, 6], [5], [7]],
      [[3], [0], [2], [1, 4], [6], [5, 7]],
      [[3], [0], [2], [1], [4, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 2 11 [3, 0, 2, 4, 6, 1, 5, 7] = out26) = true) ∧
    (decide (fastSearch 2 11 [0, 3, 2, 4, 6, 1, 7, 5] = out27) = true) ∧
    (decide (fastSearch 2 11 [3, 0, 4, 2, 6, 1, 7, 5] = out28) = true) ∧
    (decide (fastNext 2 [0, 3, 2, 4, 1, 6, 5, 7] = [[[0, 3], [2], [4], [1, 6], [5], [7]],
      [[0, 3], [2], [4], [1], [6], [5, 7]],
      [[0], [3], [2], [4], [1, 6], [5, 7]],
      [[0, 3], [2, 4], [1, 6], [5, 7]]]) = true) := by decide +kernel

theorem next25 : fastNext 2 [3, 0, 2, 1, 4, 6, 5, 7] = [[[3], [0], [2], [1, 4, 6], [5], [7]], [[3], [0, 2], [1, 4, 6], [5], [7]], [[3], [0], [2], [1, 4], [6], [5, 7]], [[3], [0], [2], [1], [4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch25.1

theorem checked26 : fastSearch 2 11 [3, 0, 2, 4, 6, 1, 5, 7] = out26 :=
  of_decide_eq_true checkedBatch25.2.1

theorem checked27 : fastSearch 2 11 [0, 3, 2, 4, 6, 1, 7, 5] = out27 :=
  of_decide_eq_true checkedBatch25.2.2.1

theorem checked28 : fastSearch 2 11 [3, 0, 4, 2, 6, 1, 7, 5] = out28 :=
  of_decide_eq_true checkedBatch25.2.2.2.1

theorem next29 : fastNext 2 [0, 3, 2, 4, 1, 6, 5, 7] = [[[0, 3], [2], [4], [1, 6], [5], [7]], [[0, 3], [2], [4], [1], [6], [5, 7]], [[0], [3], [2], [4], [1, 6], [5, 7]], [[0, 3], [2, 4], [1, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch25.2.2.2.2

def out30 : List Schedule := []

def out31 : List Schedule := []

def out32 : List Schedule := []

def out33 : List Schedule := []

def out34 : List Schedule := [[[[0, 3, 4], [2, 7], [5], [1], [6]], [[4], [3], [0, 7], [2], [5], [1, 6]], [[4], [3, 7], [0, 2, 5, 6], [1]], [[4, 7], [3, 6], [5], [2], [0], [1]], [[7], [4, 6], [3, 5], [2], [0], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

private theorem checkedBatch30 :
    (decide (fastSearch 2 12 [0, 3, 2, 1, 6, 5, 4, 7] = out30) = true) ∧
    (decide (fastSearch 2 12 [3, 0, 2, 1, 4, 5, 7, 6] = out31) = true) ∧
    (decide (fastSearch 2 11 [3, 0, 2, 4, 1, 7, 5, 6] = out32) = true) ∧
    (decide (fastSearch 2 11 [0, 3, 2, 4, 7, 5, 1, 6] = out33) = true) ∧
    (decide (fastSearch 2 11 [0, 3, 4, 2, 7, 5, 1, 6] = out34) = true) := by decide +kernel

theorem checked30 : fastSearch 2 12 [0, 3, 2, 1, 6, 5, 4, 7] = out30 :=
  of_decide_eq_true checkedBatch30.1

theorem checked31 : fastSearch 2 12 [3, 0, 2, 1, 4, 5, 7, 6] = out31 :=
  of_decide_eq_true checkedBatch30.2.1

theorem checked32 : fastSearch 2 11 [3, 0, 2, 4, 1, 7, 5, 6] = out32 :=
  of_decide_eq_true checkedBatch30.2.2.1

theorem checked33 : fastSearch 2 11 [0, 3, 2, 4, 7, 5, 1, 6] = out33 :=
  of_decide_eq_true checkedBatch30.2.2.2.1

theorem checked34 : fastSearch 2 11 [0, 3, 4, 2, 7, 5, 1, 6] = out34 :=
  of_decide_eq_true checkedBatch30.2.2.2.2

def out36 : List Schedule := []

def out37 : List Schedule := []

def out39 : List Schedule := []

private theorem checkedBatch35 :
    (decide (fastNext 2 [0, 3, 2, 4, 1, 5, 7, 6] = [[[0, 3], [2], [4], [1, 5], [7], [6]],
      [[0, 3], [2], [4], [1], [5, 7], [6]],
      [[0], [3], [2], [4], [1, 5, 7], [6]],
      [[0], [3], [2, 4], [1, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 2 11 [3, 0, 2, 1, 5, 7, 4, 6] = out36) = true) ∧
    (decide (fastSearch 2 11 [0, 3, 2, 5, 1, 7, 4, 6] = out37) = true) ∧
    (decide (fastNext 2 [0, 3, 2, 1, 5, 4, 7, 6] = [[[0, 3], [2], [1, 5], [4], [7], [6]],
      [[0, 3], [2], [1], [5], [4, 7], [6]],
      [[0], [3], [2], [1, 5], [4, 7], [6]]]) = true) ∧
    (decide (fastSearch 2 12 [3, 0, 2, 5, 4, 1, 7, 6] = out39) = true) := by decide +kernel

theorem next35 : fastNext 2 [0, 3, 2, 4, 1, 5, 7, 6] = [[[0, 3], [2], [4], [1, 5], [7], [6]], [[0, 3], [2], [4], [1], [5, 7], [6]], [[0], [3], [2], [4], [1, 5, 7], [6]], [[0], [3], [2, 4], [1, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch35.1

theorem checked36 : fastSearch 2 11 [3, 0, 2, 1, 5, 7, 4, 6] = out36 :=
  of_decide_eq_true checkedBatch35.2.1

theorem checked37 : fastSearch 2 11 [0, 3, 2, 5, 1, 7, 4, 6] = out37 :=
  of_decide_eq_true checkedBatch35.2.2.1

theorem next38 : fastNext 2 [0, 3, 2, 1, 5, 4, 7, 6] = [[[0, 3], [2], [1, 5], [4], [7], [6]], [[0, 3], [2], [1], [5], [4, 7], [6]], [[0], [3], [2], [1, 5], [4, 7], [6]]] :=
  of_decide_eq_true checkedBatch35.2.2.2.1

theorem checked39 : fastSearch 2 12 [3, 0, 2, 5, 4, 1, 7, 6] = out39 :=
  of_decide_eq_true checkedBatch35.2.2.2.2

end MarkedDeterminantCoverage2
