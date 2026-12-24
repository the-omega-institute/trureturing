/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction7
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction7.checked140
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out140 : List Schedule := []

def out141 : List Schedule := []

def out142 : List Schedule := []

def out143 : List Schedule := []

def out144 : List Schedule := []

private theorem checkedBatch140 :
    (decide (fastSearch 0 9 [0, 2, 6, 4, 7, 1, 3, 5] = out140) = true) ∧
    (decide (fastSearch 0 9 [6, 4, 2, 0, 7, 1, 3, 5] = out141) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 2, 6, 1, 7, 5, 3] = out142) = true) ∧
    (decide (fastSearch 0 9 [0, 2, 6, 4, 1, 7, 5, 3] = out143) = true) ∧
    (decide (fastSearch 0 9 [6, 4, 2, 0, 1, 7, 5, 3] = out144) = true) := by decide +kernel

theorem checked140 : fastSearch 0 9 [0, 2, 6, 4, 7, 1, 3, 5] = out140 :=
  of_decide_eq_true checkedBatch140.1

theorem checked141 : fastSearch 0 9 [6, 4, 2, 0, 7, 1, 3, 5] = out141 :=
  of_decide_eq_true checkedBatch140.2.1

theorem checked142 : fastSearch 0 9 [0, 4, 2, 6, 1, 7, 5, 3] = out142 :=
  of_decide_eq_true checkedBatch140.2.2.1

theorem checked143 : fastSearch 0 9 [0, 2, 6, 4, 1, 7, 5, 3] = out143 :=
  of_decide_eq_true checkedBatch140.2.2.2.1

theorem checked144 : fastSearch 0 9 [6, 4, 2, 0, 1, 7, 5, 3] = out144 :=
  of_decide_eq_true checkedBatch140.2.2.2.2

def out145 : List Schedule := []

def out146 : List Schedule := []

def out147 : List Schedule := []

def out148 : List Schedule := []

def out149 : List Schedule := []

private theorem checkedBatch145 :
    (decide (fastSearch 0 9 [0, 2, 4, 6, 7, 1, 5, 3] = out145) = true) ∧
    (decide (fastSearch 0 9 [4, 2, 0, 6, 7, 1, 5, 3] = out146) = true) ∧
    (decide (fastSearch 0 9 [2, 0, 6, 4, 7, 1, 5, 3] = out147) = true) ∧
    (decide (fastSearch 0 9 [0, 6, 4, 2, 7, 1, 5, 3] = out148) = true) ∧
    (decide (fastSearch 0 9 [6, 4, 2, 0, 7, 1, 5, 3] = out149) = true) := by decide +kernel

theorem checked145 : fastSearch 0 9 [0, 2, 4, 6, 7, 1, 5, 3] = out145 :=
  of_decide_eq_true checkedBatch145.1

theorem checked146 : fastSearch 0 9 [4, 2, 0, 6, 7, 1, 5, 3] = out146 :=
  of_decide_eq_true checkedBatch145.2.1

theorem checked147 : fastSearch 0 9 [2, 0, 6, 4, 7, 1, 5, 3] = out147 :=
  of_decide_eq_true checkedBatch145.2.2.1

theorem checked148 : fastSearch 0 9 [0, 6, 4, 2, 7, 1, 5, 3] = out148 :=
  of_decide_eq_true checkedBatch145.2.2.2.1

theorem checked149 : fastSearch 0 9 [6, 4, 2, 0, 7, 1, 5, 3] = out149 :=
  of_decide_eq_true checkedBatch145.2.2.2.2

def out151 : List Schedule := []

def out153 : List Schedule := []

def out154 : List Schedule := []

private theorem checkedBatch150 :
    (decide (fastNext 0 [0, 2, 4, 6, 1, 7, 3, 5] = [[[0], [2, 4, 6], [1], [7], [3], [5]],
      [[0], [2, 4], [6], [1, 7], [3], [5]],
      [[0], [2], [4, 6], [1, 7], [3], [5]],
      [[0, 2, 4, 6], [1, 7], [3], [5]],
      [[0], [2, 4], [6], [1], [7], [3, 5]],
      [[0], [2], [4, 6], [1], [7], [3, 5]],
      [[0, 2, 4, 6], [1], [7], [3, 5]],
      [[0], [2], [4], [6], [1, 7], [3, 5]],
      [[0, 2, 4], [6], [1, 7], [3, 5]],
      [[0, 2], [4, 6], [1, 7], [3, 5]],
      [[0], [2, 4, 6], [1, 7], [3, 5]],
      [[0, 2, 4, 6], [1, 7], [3, 5]]]) = true) ∧
    (decide (fastSearch 0 10 [4, 2, 0, 6, 1, 7, 3, 5] = out151) = true) ∧
    (decide (fastNext 0 [0, 2, 4, 1, 6, 3, 7, 5] = [[[0], [2, 4], [1, 6], [3], [7], [5]],
      [[0], [2, 4], [1], [6], [3, 7], [5]],
      [[0], [2], [4], [1, 6], [3, 7], [5]],
      [[0, 2, 4], [1, 6], [3, 7], [5]]]) = true) ∧
    (decide (fastSearch 0 11 [4, 2, 0, 1, 6, 3, 7, 5] = out153) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 2, 6, 3, 1, 7, 5] = out154) = true) := by decide +kernel

theorem next150 : fastNext 0 [0, 2, 4, 6, 1, 7, 3, 5] = [[[0], [2, 4, 6], [1], [7], [3], [5]], [[0], [2, 4], [6], [1, 7], [3], [5]], [[0], [2], [4, 6], [1, 7], [3], [5]], [[0, 2, 4, 6], [1, 7], [3], [5]], [[0], [2, 4], [6], [1], [7], [3, 5]], [[0], [2], [4, 6], [1], [7], [3, 5]], [[0, 2, 4, 6], [1], [7], [3, 5]], [[0], [2], [4], [6], [1, 7], [3, 5]], [[0, 2, 4], [6], [1, 7], [3, 5]], [[0, 2], [4, 6], [1, 7], [3, 5]], [[0], [2, 4, 6], [1, 7], [3, 5]], [[0, 2, 4, 6], [1, 7], [3, 5]]] :=
  of_decide_eq_true checkedBatch150.1

theorem checked151 : fastSearch 0 10 [4, 2, 0, 6, 1, 7, 3, 5] = out151 :=
  of_decide_eq_true checkedBatch150.2.1

theorem next152 : fastNext 0 [0, 2, 4, 1, 6, 3, 7, 5] = [[[0], [2, 4], [1, 6], [3], [7], [5]], [[0], [2, 4], [1], [6], [3, 7], [5]], [[0], [2], [4], [1, 6], [3, 7], [5]], [[0, 2, 4], [1, 6], [3, 7], [5]]] :=
  of_decide_eq_true checkedBatch150.2.2.1

theorem checked153 : fastSearch 0 11 [4, 2, 0, 1, 6, 3, 7, 5] = out153 :=
  of_decide_eq_true checkedBatch150.2.2.2.1

theorem checked154 : fastSearch 0 11 [0, 4, 2, 6, 3, 1, 7, 5] = out154 :=
  of_decide_eq_true checkedBatch150.2.2.2.2

def out155 : List Schedule := []

def out157 : List Schedule := []

def out158 : List Schedule := []

def out159 : List Schedule := []

private theorem checkedBatch155 :
    (decide (fastSearch 0 11 [4, 2, 0, 6, 3, 1, 7, 5] = out155) = true) ∧
    (decide (fastNext 0 [0, 2, 4, 1, 3, 6, 5, 7] = [[[0], [2, 4], [1, 3], [6], [5], [7]],
      [[0], [2, 4], [1], [3, 6], [5], [7]],
      [[0], [2], [4], [1, 3, 6], [5], [7]],
      [[0, 2], [4], [1, 3, 6], [5], [7]],
      [[0, 2, 4], [1, 3, 6], [5], [7]],
      [[0], [2, 4], [1], [3], [6], [5, 7]],
      [[0], [2], [4], [1, 3], [6], [5, 7]],
      [[0, 2, 4], [1, 3], [6], [5, 7]],
      [[0], [2], [4], [1], [3, 6], [5, 7]],
      [[0, 2, 4], [1], [3, 6], [5, 7]],
      [[0], [2, 4], [1, 3, 6], [5, 7]],
      [[0, 2, 4], [1, 3, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 6, 4, 1, 5, 3, 7] = out157) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 6, 4, 1, 5, 3, 7] = out158) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 4, 1, 6, 5, 7, 3] = out159) = true) := by decide +kernel

theorem checked155 : fastSearch 0 11 [4, 2, 0, 6, 3, 1, 7, 5] = out155 :=
  of_decide_eq_true checkedBatch155.1

theorem next156 : fastNext 0 [0, 2, 4, 1, 3, 6, 5, 7] = [[[0], [2, 4], [1, 3], [6], [5], [7]], [[0], [2, 4], [1], [3, 6], [5], [7]], [[0], [2], [4], [1, 3, 6], [5], [7]], [[0, 2], [4], [1, 3, 6], [5], [7]], [[0, 2, 4], [1, 3, 6], [5], [7]], [[0], [2, 4], [1], [3], [6], [5, 7]], [[0], [2], [4], [1, 3], [6], [5, 7]], [[0, 2, 4], [1, 3], [6], [5, 7]], [[0], [2], [4], [1], [3, 6], [5, 7]], [[0, 2, 4], [1], [3, 6], [5, 7]], [[0], [2, 4], [1, 3, 6], [5, 7]], [[0, 2, 4], [1, 3, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch155.2.1

theorem checked157 : fastSearch 0 11 [0, 2, 6, 4, 1, 5, 3, 7] = out157 :=
  of_decide_eq_true checkedBatch155.2.2.1

theorem checked158 : fastSearch 0 11 [2, 0, 6, 4, 1, 5, 3, 7] = out158 :=
  of_decide_eq_true checkedBatch155.2.2.2.1

theorem checked159 : fastSearch 0 11 [0, 2, 4, 1, 6, 5, 7, 3] = out159 :=
  of_decide_eq_true checkedBatch155.2.2.2.2

end MarkedDeterminantCoverage0
