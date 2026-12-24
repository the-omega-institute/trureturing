/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction7
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction7.checked140
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out140 : List Schedule := []

def out142 : List Schedule := [[[[4], [0], [1], [3], [2, 6, 7], [5]], [[4], [0], [1, 3, 7], [6], [2], [5]], [[4], [0, 7], [3], [1, 6], [2], [5]], [[4], [7], [0], [3, 6], [1, 2, 5]], [[4, 7], [0, 6], [3], [5], [2], [1]], [[7], [4], [6], [0, 3, 5], [2], [1]], [[7], [4, 6], [5], [3], [0, 2], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

def out143 : List Schedule := []

def out144 : List Schedule := [[[[4], [0, 6], [3], [2], [1, 7], [5]], [[4], [6], [0], [3], [2, 7], [1, 5]], [[4], [6], [0, 3, 7], [2], [5], [1]], [[4], [6], [7], [3], [0, 2, 5], [1]], [[4, 6, 7], [3, 5], [2], [0], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

private theorem checkedBatch140 :
    (decide (fastSearch 3 10 [4, 6, 3, 1, 0, 7, 5, 2] = out140) = true) ∧
    (decide (fastNext 3 [4, 0, 1, 3, 6, 2, 5, 7] = [[[4], [0], [1, 3, 6], [2], [5], [7]],
      [[4], [0, 1], [3], [6], [2, 5], [7]],
      [[4], [0, 1, 3, 6], [2, 5], [7]],
      [[4], [0, 1], [3], [6], [2], [5, 7]],
      [[4], [0, 1, 3, 6], [2], [5, 7]],
      [[4], [0], [1], [3], [6], [2, 5, 7]],
      [[4], [0], [1, 3], [6], [2, 5, 7]],
      [[4], [0, 1, 3], [6], [2, 5, 7]],
      [[4], [0], [1], [3, 6], [2, 5, 7]],
      [[4], [0], [1, 3, 6], [2, 5, 7]],
      [[4], [0, 1, 3, 6], [2, 5, 7]]]) = true) ∧
    (decide (fastSearch 3 11 [4, 0, 1, 3, 2, 6, 7, 5] = out142) = true) ∧
    (decide (fastSearch 3 9 [6, 4, 0, 3, 1, 2, 7, 5] = out143) = true) ∧
    (decide (fastSearch 3 9 [4, 0, 6, 3, 2, 1, 7, 5] = out144) = true) := by decide +kernel

theorem checked140 : fastSearch 3 10 [4, 6, 3, 1, 0, 7, 5, 2] = out140 :=
  of_decide_eq_true checkedBatch140.1

theorem next141 : fastNext 3 [4, 0, 1, 3, 6, 2, 5, 7] = [[[4], [0], [1, 3, 6], [2], [5], [7]], [[4], [0, 1], [3], [6], [2, 5], [7]], [[4], [0, 1, 3, 6], [2, 5], [7]], [[4], [0, 1], [3], [6], [2], [5, 7]], [[4], [0, 1, 3, 6], [2], [5, 7]], [[4], [0], [1], [3], [6], [2, 5, 7]], [[4], [0], [1, 3], [6], [2, 5, 7]], [[4], [0, 1, 3], [6], [2, 5, 7]], [[4], [0], [1], [3, 6], [2, 5, 7]], [[4], [0], [1, 3, 6], [2, 5, 7]], [[4], [0, 1, 3, 6], [2, 5, 7]]] :=
  of_decide_eq_true checkedBatch140.2.1

theorem checked142 : fastSearch 3 11 [4, 0, 1, 3, 2, 6, 7, 5] = out142 :=
  of_decide_eq_true checkedBatch140.2.2.1

theorem checked143 : fastSearch 3 9 [6, 4, 0, 3, 1, 2, 7, 5] = out143 :=
  of_decide_eq_true checkedBatch140.2.2.2.1

theorem checked144 : fastSearch 3 9 [4, 0, 6, 3, 2, 1, 7, 5] = out144 :=
  of_decide_eq_true checkedBatch140.2.2.2.2

def out145 : List Schedule := []

def out146 : List Schedule := []

def out147 : List Schedule := [[[[0, 6], [4], [3], [1, 7], [2], [5]], [[6], [0], [4], [3, 7], [1, 2, 5]], [[6], [0, 4, 7], [3], [5], [2], [1]], [[6], [7], [4], [0, 3, 5], [2], [1]], [[6, 7], [4], [5], [3], [0, 2], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]], [[[0, 6], [4], [3], [1, 7], [2], [5]], [[6], [0], [4], [3, 7], [1, 2, 5]], [[6], [0, 4, 7], [3], [5], [2], [1]], [[6], [7], [4], [0, 3, 5], [2], [1]], [[6], [7], [4, 5], [3], [0, 2], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]]]

def out148 : List Schedule := [[[[0, 4, 6], [3, 7], [2], [1], [5]], [[6], [4], [0, 7], [3], [2], [1, 5]], [[6], [4, 7], [0], [3], [2, 5], [1]], [[6], [7], [4], [0, 3, 5], [2], [1]], [[6, 7], [4], [5], [3], [0, 2], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]], [[[0, 4, 6], [3, 7], [2], [1], [5]], [[6], [4], [0, 7], [3], [2], [1, 5]], [[6], [4, 7], [0], [3], [2, 5], [1]], [[6], [7], [4], [0, 3, 5], [2], [1]], [[6], [7], [4, 5], [3], [0, 2], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]]]

def out149 : List Schedule := []

private theorem checkedBatch145 :
    (decide (fastSearch 3 9 [0, 6, 4, 3, 2, 1, 7, 5] = out145) = true) ∧
    (decide (fastSearch 3 9 [4, 0, 6, 3, 1, 7, 2, 5] = out146) = true) ∧
    (decide (fastSearch 3 9 [0, 6, 4, 3, 1, 7, 2, 5] = out147) = true) ∧
    (decide (fastSearch 3 9 [0, 4, 6, 3, 7, 2, 1, 5] = out148) = true) ∧
    (decide (fastSearch 3 9 [6, 4, 0, 3, 7, 2, 1, 5] = out149) = true) := by decide +kernel

theorem checked145 : fastSearch 3 9 [0, 6, 4, 3, 2, 1, 7, 5] = out145 :=
  of_decide_eq_true checkedBatch145.1

theorem checked146 : fastSearch 3 9 [4, 0, 6, 3, 1, 7, 2, 5] = out146 :=
  of_decide_eq_true checkedBatch145.2.1

theorem checked147 : fastSearch 3 9 [0, 6, 4, 3, 1, 7, 2, 5] = out147 :=
  of_decide_eq_true checkedBatch145.2.2.1

theorem checked148 : fastSearch 3 9 [0, 4, 6, 3, 7, 2, 1, 5] = out148 :=
  of_decide_eq_true checkedBatch145.2.2.2.1

theorem checked149 : fastSearch 3 9 [6, 4, 0, 3, 7, 2, 1, 5] = out149 :=
  of_decide_eq_true checkedBatch145.2.2.2.2

def out151 : List Schedule := []

def out152 : List Schedule := []

def out153 : List Schedule := []

def out154 : List Schedule := []

private theorem checkedBatch150 :
    (decide (fastNext 3 [0, 4, 6, 3, 1, 2, 7, 5] = [[[0, 4, 6], [3], [1], [2], [7], [5]],
      [[0, 4], [6], [3], [1, 2], [7], [5]],
      [[0], [4, 6], [3], [1, 2], [7], [5]],
      [[0, 4], [6], [3], [1], [2, 7], [5]],
      [[0], [4, 6], [3], [1], [2, 7], [5]],
      [[0], [4], [6], [3], [1, 2, 7], [5]],
      [[0, 4, 6], [3], [1, 2, 7], [5]]]) = true) ∧
    (decide (fastSearch 3 9 [4, 7, 6, 3, 1, 0, 2, 5] = out151) = true) ∧
    (decide (fastSearch 3 9 [4, 6, 3, 1, 0, 7, 5, 2] = out152) = true) ∧
    (decide (fastSearch 3 9 [4, 0, 1, 3, 7, 6, 5, 2] = out153) = true) ∧
    (decide (fastSearch 3 9 [4, 3, 1, 0, 7, 6, 5, 2] = out154) = true) := by decide +kernel

theorem next150 : fastNext 3 [0, 4, 6, 3, 1, 2, 7, 5] = [[[0, 4, 6], [3], [1], [2], [7], [5]], [[0, 4], [6], [3], [1, 2], [7], [5]], [[0], [4, 6], [3], [1, 2], [7], [5]], [[0, 4], [6], [3], [1], [2, 7], [5]], [[0], [4, 6], [3], [1], [2, 7], [5]], [[0], [4], [6], [3], [1, 2, 7], [5]], [[0, 4, 6], [3], [1, 2, 7], [5]]] :=
  of_decide_eq_true checkedBatch150.1

theorem checked151 : fastSearch 3 9 [4, 7, 6, 3, 1, 0, 2, 5] = out151 :=
  of_decide_eq_true checkedBatch150.2.1

theorem checked152 : fastSearch 3 9 [4, 6, 3, 1, 0, 7, 5, 2] = out152 :=
  of_decide_eq_true checkedBatch150.2.2.1

theorem checked153 : fastSearch 3 9 [4, 0, 1, 3, 7, 6, 5, 2] = out153 :=
  of_decide_eq_true checkedBatch150.2.2.2.1

theorem checked154 : fastSearch 3 9 [4, 3, 1, 0, 7, 6, 5, 2] = out154 :=
  of_decide_eq_true checkedBatch150.2.2.2.2

def out155 : List Schedule := []

def out156 : List Schedule := []

def out158 : List Schedule := []

private theorem checkedBatch155 :
    (decide (fastSearch 3 9 [4, 0, 7, 6, 3, 1, 5, 2] = out155) = true) ∧
    (decide (fastSearch 3 9 [4, 7, 6, 3, 1, 0, 5, 2] = out156) = true) ∧
    (decide (fastNext 3 [4, 0, 1, 3, 6, 7, 2, 5] = [[[4], [0], [1, 3, 6], [7], [2], [5]],
      [[4], [0, 1], [3], [6, 7], [2], [5]],
      [[4], [0, 1, 3, 6, 7], [2], [5]],
      [[4], [0, 1], [3], [6], [7], [2, 5]],
      [[4], [0, 1, 3, 6], [7], [2, 5]],
      [[4], [0], [1], [3], [6, 7], [2, 5]],
      [[4], [0, 1, 3], [6, 7], [2, 5]],
      [[4], [0, 1], [3, 6, 7], [2, 5]],
      [[4], [0], [1, 3, 6, 7], [2, 5]],
      [[4], [0, 1, 3, 6, 7], [2, 5]]]) = true) ∧
    (decide (fastSearch 3 10 [4, 0, 6, 3, 1, 7, 2, 5] = out158) = true) ∧
    (decide (fastNext 3 [0, 4, 1, 3, 6, 2, 7, 5] = [[[0], [4], [1, 3, 6], [2], [7], [5]],
      [[0, 4], [1], [3], [6], [2, 7], [5]],
      [[0, 4], [1, 3, 6], [2, 7], [5]]]) = true) := by decide +kernel

theorem checked155 : fastSearch 3 9 [4, 0, 7, 6, 3, 1, 5, 2] = out155 :=
  of_decide_eq_true checkedBatch155.1

theorem checked156 : fastSearch 3 9 [4, 7, 6, 3, 1, 0, 5, 2] = out156 :=
  of_decide_eq_true checkedBatch155.2.1

theorem next157 : fastNext 3 [4, 0, 1, 3, 6, 7, 2, 5] = [[[4], [0], [1, 3, 6], [7], [2], [5]], [[4], [0, 1], [3], [6, 7], [2], [5]], [[4], [0, 1, 3, 6, 7], [2], [5]], [[4], [0, 1], [3], [6], [7], [2, 5]], [[4], [0, 1, 3, 6], [7], [2, 5]], [[4], [0], [1], [3], [6, 7], [2, 5]], [[4], [0, 1, 3], [6, 7], [2, 5]], [[4], [0, 1], [3, 6, 7], [2, 5]], [[4], [0], [1, 3, 6, 7], [2, 5]], [[4], [0, 1, 3, 6, 7], [2, 5]]] :=
  of_decide_eq_true checkedBatch155.2.2.1

theorem checked158 : fastSearch 3 10 [4, 0, 6, 3, 1, 7, 2, 5] = out158 :=
  of_decide_eq_true checkedBatch155.2.2.2.1

theorem next159 : fastNext 3 [0, 4, 1, 3, 6, 2, 7, 5] = [[[0], [4], [1, 3, 6], [2], [7], [5]], [[0, 4], [1], [3], [6], [2, 7], [5]], [[0, 4], [1, 3, 6], [2, 7], [5]]] :=
  of_decide_eq_true checkedBatch155.2.2.2.2

end MarkedDeterminantCoverage3
