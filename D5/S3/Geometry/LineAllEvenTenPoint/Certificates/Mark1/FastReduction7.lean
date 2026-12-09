/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction7
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction7.checked140
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out140 : List Schedule := []

def out141 : List Schedule := []

def out142 : List Schedule := []

def out144 : List Schedule := []

private theorem checkedBatch140 :
    (decide (fastSearch 1 11 [0, 1, 5, 2, 6, 4, 7, 3] = out140) = true) ∧
    (decide (fastSearch 1 11 [5, 1, 0, 2, 6, 4, 7, 3] = out141) = true) ∧
    (decide (fastSearch 1 11 [5, 1, 0, 6, 4, 2, 7, 3] = out142) = true) ∧
    (decide (fastNext 1 [0, 1, 5, 2, 4, 6, 3, 7] = [[[0, 1, 5], [2], [4], [6], [3], [7]],
      [[0], [1], [5], [2, 4, 6], [3], [7]],
      [[0, 1], [5], [2, 4, 6], [3], [7]],
      [[0], [1, 5], [2, 4, 6], [3], [7]],
      [[0, 1, 5], [2, 4, 6], [3], [7]],
      [[0], [1], [5], [2, 4], [6], [3, 7]],
      [[0, 1, 5], [2, 4], [6], [3, 7]],
      [[0], [1], [5], [2], [4, 6], [3, 7]],
      [[0, 1, 5], [2], [4, 6], [3, 7]],
      [[0, 1, 5], [2, 4, 6], [3, 7]]]) = true) ∧
    (decide (fastSearch 1 12 [5, 2, 1, 0, 4, 6, 3, 7] = out144) = true) := by decide +kernel

theorem checked140 : fastSearch 1 11 [0, 1, 5, 2, 6, 4, 7, 3] = out140 :=
  of_decide_eq_true checkedBatch140.1

theorem checked141 : fastSearch 1 11 [5, 1, 0, 2, 6, 4, 7, 3] = out141 :=
  of_decide_eq_true checkedBatch140.2.1

theorem checked142 : fastSearch 1 11 [5, 1, 0, 6, 4, 2, 7, 3] = out142 :=
  of_decide_eq_true checkedBatch140.2.2.1

theorem next143 : fastNext 1 [0, 1, 5, 2, 4, 6, 3, 7] = [[[0, 1, 5], [2], [4], [6], [3], [7]], [[0], [1], [5], [2, 4, 6], [3], [7]], [[0, 1], [5], [2, 4, 6], [3], [7]], [[0], [1, 5], [2, 4, 6], [3], [7]], [[0, 1, 5], [2, 4, 6], [3], [7]], [[0], [1], [5], [2, 4], [6], [3, 7]], [[0, 1, 5], [2, 4], [6], [3, 7]], [[0], [1], [5], [2], [4, 6], [3, 7]], [[0, 1, 5], [2], [4, 6], [3, 7]], [[0, 1, 5], [2, 4, 6], [3, 7]]] :=
  of_decide_eq_true checkedBatch140.2.2.2.1

theorem checked144 : fastSearch 1 12 [5, 2, 1, 0, 4, 6, 3, 7] = out144 :=
  of_decide_eq_true checkedBatch140.2.2.2.2

def out145 : List Schedule := []

def out146 : List Schedule := []

def out147 : List Schedule := []

def out149 : List Schedule := []

private theorem checkedBatch145 :
    (decide (fastSearch 1 11 [5, 1, 0, 2, 4, 3, 7, 6] = out145) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 5, 4, 2, 7, 3, 6] = out146) = true) ∧
    (decide (fastSearch 1 11 [5, 1, 0, 4, 2, 7, 3, 6] = out147) = true) ∧
    (decide (fastNext 1 [0, 1, 5, 2, 4, 3, 7, 6] = [[[0, 1, 5], [2], [4], [3], [7], [6]],
      [[0], [1], [5], [2, 4], [3, 7], [6]],
      [[0, 1, 5], [2, 4], [3, 7], [6]]]) = true) ∧
    (decide (fastSearch 1 12 [5, 2, 1, 0, 4, 3, 7, 6] = out149) = true) := by decide +kernel

theorem checked145 : fastSearch 1 11 [5, 1, 0, 2, 4, 3, 7, 6] = out145 :=
  of_decide_eq_true checkedBatch145.1

theorem checked146 : fastSearch 1 11 [0, 1, 5, 4, 2, 7, 3, 6] = out146 :=
  of_decide_eq_true checkedBatch145.2.1

theorem checked147 : fastSearch 1 11 [5, 1, 0, 4, 2, 7, 3, 6] = out147 :=
  of_decide_eq_true checkedBatch145.2.2.1

theorem next148 : fastNext 1 [0, 1, 5, 2, 4, 3, 7, 6] = [[[0, 1, 5], [2], [4], [3], [7], [6]], [[0], [1], [5], [2, 4], [3, 7], [6]], [[0, 1, 5], [2, 4], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch145.2.2.2.1

theorem checked149 : fastSearch 1 12 [5, 2, 1, 0, 4, 3, 7, 6] = out149 :=
  of_decide_eq_true checkedBatch145.2.2.2.2

def out150 : List Schedule := []

def out151 : List Schedule := []

def out152 : List Schedule := []

def out153 : List Schedule := []

def out154 : List Schedule := []

private theorem checkedBatch150 :
    (decide (fastSearch 1 12 [0, 1, 2, 5, 4, 7, 6, 3] = out150) = true) ∧
    (decide (fastSearch 1 12 [1, 0, 2, 5, 4, 7, 6, 3] = out151) = true) ∧
    (decide (fastSearch 1 12 [0, 2, 1, 5, 4, 7, 6, 3] = out152) = true) ∧
    (decide (fastSearch 1 12 [2, 1, 0, 5, 4, 7, 6, 3] = out153) = true) ∧
    (decide (fastSearch 1 12 [0, 5, 2, 1, 4, 7, 6, 3] = out154) = true) := by decide +kernel

theorem checked150 : fastSearch 1 12 [0, 1, 2, 5, 4, 7, 6, 3] = out150 :=
  of_decide_eq_true checkedBatch150.1

theorem checked151 : fastSearch 1 12 [1, 0, 2, 5, 4, 7, 6, 3] = out151 :=
  of_decide_eq_true checkedBatch150.2.1

theorem checked152 : fastSearch 1 12 [0, 2, 1, 5, 4, 7, 6, 3] = out152 :=
  of_decide_eq_true checkedBatch150.2.2.1

theorem checked153 : fastSearch 1 12 [2, 1, 0, 5, 4, 7, 6, 3] = out153 :=
  of_decide_eq_true checkedBatch150.2.2.2.1

theorem checked154 : fastSearch 1 12 [0, 5, 2, 1, 4, 7, 6, 3] = out154 :=
  of_decide_eq_true checkedBatch150.2.2.2.2

def out155 : List Schedule := []

def out157 : List Schedule := []

def out158 : List Schedule := []

def out159 : List Schedule := []

private theorem checkedBatch155 :
    (decide (fastSearch 1 12 [5, 2, 1, 0, 4, 7, 6, 3] = out155) = true) ∧
    (decide (fastNext 1 [0, 1, 2, 5, 4, 3, 6, 7] = [[[0, 1, 2], [5], [4], [3], [6], [7]],
      [[0], [1], [2, 5], [4], [3, 6], [7]],
      [[0, 1, 2, 5], [4], [3, 6], [7]],
      [[0], [1], [2, 5], [4], [3], [6, 7]],
      [[0, 1, 2, 5], [4], [3], [6, 7]],
      [[0], [1], [2], [5], [4], [3, 6, 7]],
      [[0, 1], [2], [5], [4], [3, 6, 7]],
      [[0], [1, 2], [5], [4], [3, 6, 7]],
      [[0, 1, 2], [5], [4], [3, 6, 7]],
      [[0], [1, 2, 5], [4], [3, 6, 7]],
      [[0, 1, 2, 5], [4], [3, 6, 7]]]) = true) ∧
    (decide (fastSearch 1 12 [1, 5, 2, 0, 4, 3, 6, 7] = out157) = true) ∧
    (decide (fastSearch 1 10 [1, 5, 2, 6, 0, 4, 3, 7] = out158) = true) ∧
    (decide (fastSearch 1 10 [1, 5, 2, 0, 6, 4, 7, 3] = out159) = true) := by decide +kernel

theorem checked155 : fastSearch 1 12 [5, 2, 1, 0, 4, 7, 6, 3] = out155 :=
  of_decide_eq_true checkedBatch155.1

theorem next156 : fastNext 1 [0, 1, 2, 5, 4, 3, 6, 7] = [[[0, 1, 2], [5], [4], [3], [6], [7]], [[0], [1], [2, 5], [4], [3, 6], [7]], [[0, 1, 2, 5], [4], [3, 6], [7]], [[0], [1], [2, 5], [4], [3], [6, 7]], [[0, 1, 2, 5], [4], [3], [6, 7]], [[0], [1], [2], [5], [4], [3, 6, 7]], [[0, 1], [2], [5], [4], [3, 6, 7]], [[0], [1, 2], [5], [4], [3, 6, 7]], [[0, 1, 2], [5], [4], [3, 6, 7]], [[0], [1, 2, 5], [4], [3, 6, 7]], [[0, 1, 2, 5], [4], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch155.2.1

theorem checked157 : fastSearch 1 12 [1, 5, 2, 0, 4, 3, 6, 7] = out157 :=
  of_decide_eq_true checkedBatch155.2.2.1

theorem checked158 : fastSearch 1 10 [1, 5, 2, 6, 0, 4, 3, 7] = out158 :=
  of_decide_eq_true checkedBatch155.2.2.2.1

theorem checked159 : fastSearch 1 10 [1, 5, 2, 0, 6, 4, 7, 3] = out159 :=
  of_decide_eq_true checkedBatch155.2.2.2.2

end MarkedDeterminantCoverage1
