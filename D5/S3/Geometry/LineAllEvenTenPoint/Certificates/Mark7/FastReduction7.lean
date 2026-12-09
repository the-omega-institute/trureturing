/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction7
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction7.checked140
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out140 : List Schedule := []

def out141 : List Schedule := []

def out142 : List Schedule := []

def out143 : List Schedule := []

def out144 : List Schedule := []

private theorem checkedBatch140 :
    (decide (fastSearch 7 10 [3, 1, 0, 5, 6, 2, 4, 7] = out140) = true) ∧
    (decide (fastSearch 7 9 [5, 3, 1, 0, 6, 2, 4, 7] = out141) = true) ∧
    (decide (fastSearch 7 9 [3, 1, 5, 6, 0, 2, 4, 7] = out142) = true) ∧
    (decide (fastSearch 7 9 [1, 5, 3, 6, 0, 2, 4, 7] = out143) = true) ∧
    (decide (fastSearch 7 9 [3, 1, 5, 0, 6, 4, 2, 7] = out144) = true) := by decide +kernel

theorem checked140 : fastSearch 7 10 [3, 1, 0, 5, 6, 2, 4, 7] = out140 :=
  of_decide_eq_true checkedBatch140.1

theorem checked141 : fastSearch 7 9 [5, 3, 1, 0, 6, 2, 4, 7] = out141 :=
  of_decide_eq_true checkedBatch140.2.1

theorem checked142 : fastSearch 7 9 [3, 1, 5, 6, 0, 2, 4, 7] = out142 :=
  of_decide_eq_true checkedBatch140.2.2.1

theorem checked143 : fastSearch 7 9 [1, 5, 3, 6, 0, 2, 4, 7] = out143 :=
  of_decide_eq_true checkedBatch140.2.2.2.1

theorem checked144 : fastSearch 7 9 [3, 1, 5, 0, 6, 4, 2, 7] = out144 :=
  of_decide_eq_true checkedBatch140.2.2.2.2

def out145 : List Schedule := []

def out146 : List Schedule := []

def out147 : List Schedule := []

def out148 : List Schedule := []

def out149 : List Schedule := []

private theorem checkedBatch145 :
    (decide (fastSearch 7 9 [1, 5, 3, 0, 6, 4, 2, 7] = out145) = true) ∧
    (decide (fastSearch 7 9 [1, 3, 5, 6, 0, 4, 2, 7] = out146) = true) ∧
    (decide (fastSearch 7 9 [5, 3, 1, 6, 0, 4, 2, 7] = out147) = true) ∧
    (decide (fastSearch 7 9 [5, 3, 1, 0, 6, 2, 7, 4] = out148) = true) ∧
    (decide (fastSearch 7 9 [5, 3, 1, 0, 6, 7, 4, 2] = out149) = true) := by decide +kernel

theorem checked145 : fastSearch 7 9 [1, 5, 3, 0, 6, 4, 2, 7] = out145 :=
  of_decide_eq_true checkedBatch145.1

theorem checked146 : fastSearch 7 9 [1, 3, 5, 6, 0, 4, 2, 7] = out146 :=
  of_decide_eq_true checkedBatch145.2.1

theorem checked147 : fastSearch 7 9 [5, 3, 1, 6, 0, 4, 2, 7] = out147 :=
  of_decide_eq_true checkedBatch145.2.2.1

theorem checked148 : fastSearch 7 9 [5, 3, 1, 0, 6, 2, 7, 4] = out148 :=
  of_decide_eq_true checkedBatch145.2.2.2.1

theorem checked149 : fastSearch 7 9 [5, 3, 1, 0, 6, 7, 4, 2] = out149 :=
  of_decide_eq_true checkedBatch145.2.2.2.2

def out150 : List Schedule := []

def out151 : List Schedule := []

def out152 : List Schedule := []

def out154 : List Schedule := []

private theorem checkedBatch150 :
    (decide (fastSearch 7 9 [3, 1, 5, 6, 0, 7, 4, 2] = out150) = true) ∧
    (decide (fastSearch 7 9 [1, 5, 3, 6, 0, 7, 4, 2] = out151) = true) ∧
    (decide (fastSearch 7 9 [5, 3, 1, 6, 0, 7, 4, 2] = out152) = true) ∧
    (decide (fastNext 7 [1, 3, 5, 0, 6, 2, 4, 7] = [[[1, 3, 5], [0], [6], [2], [4], [7]],
      [[1, 3], [5], [0, 6], [2], [4], [7]],
      [[1], [3, 5], [0, 6], [2], [4], [7]],
      [[1, 3], [5], [0], [6], [2, 4], [7]],
      [[1], [3, 5], [0], [6], [2, 4], [7]],
      [[1], [3], [5], [0, 6], [2, 4], [7]],
      [[1, 3, 5], [0, 6], [2, 4], [7]],
      [[1, 3, 5], [0], [6], [2], [4, 7]],
      [[1, 3, 5], [0], [6], [2, 4, 7]],
      [[1, 3], [5], [0, 6], [2, 4, 7]],
      [[1], [3, 5], [0, 6], [2, 4, 7]],
      [[1, 3, 5], [0, 6], [2, 4, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 5, 0, 6, 2, 7, 4] = out154) = true) := by decide +kernel

theorem checked150 : fastSearch 7 9 [3, 1, 5, 6, 0, 7, 4, 2] = out150 :=
  of_decide_eq_true checkedBatch150.1

theorem checked151 : fastSearch 7 9 [1, 5, 3, 6, 0, 7, 4, 2] = out151 :=
  of_decide_eq_true checkedBatch150.2.1

theorem checked152 : fastSearch 7 9 [5, 3, 1, 6, 0, 7, 4, 2] = out152 :=
  of_decide_eq_true checkedBatch150.2.2.1

theorem next153 : fastNext 7 [1, 3, 5, 0, 6, 2, 4, 7] = [[[1, 3, 5], [0], [6], [2], [4], [7]], [[1, 3], [5], [0, 6], [2], [4], [7]], [[1], [3, 5], [0, 6], [2], [4], [7]], [[1, 3], [5], [0], [6], [2, 4], [7]], [[1], [3, 5], [0], [6], [2, 4], [7]], [[1], [3], [5], [0, 6], [2, 4], [7]], [[1, 3, 5], [0, 6], [2, 4], [7]], [[1, 3, 5], [0], [6], [2], [4, 7]], [[1, 3, 5], [0], [6], [2, 4, 7]], [[1, 3], [5], [0, 6], [2, 4, 7]], [[1], [3, 5], [0, 6], [2, 4, 7]], [[1, 3, 5], [0, 6], [2, 4, 7]]] :=
  of_decide_eq_true checkedBatch150.2.2.2.1

theorem checked154 : fastSearch 7 10 [3, 1, 5, 0, 6, 2, 7, 4] = out154 :=
  of_decide_eq_true checkedBatch150.2.2.2.2

def out156 : List Schedule := []

def out157 : List Schedule := []

def out158 : List Schedule := []

def out159 : List Schedule := []

private theorem checkedBatch155 :
    (decide (fastNext 7 [1, 3, 0, 5, 2, 6, 4, 7] = [[[1, 3], [0, 5], [2], [6], [4], [7]],
      [[1, 3], [0], [5], [2, 6], [4], [7]],
      [[1], [3], [0, 5], [2, 6], [4], [7]],
      [[1, 3], [0, 5], [2, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 5, 2, 0, 6, 4, 7] = out156) = true) ∧
    (decide (fastSearch 7 11 [1, 3, 5, 2, 0, 4, 7, 6] = out157) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 2, 0, 5, 7, 6, 4] = out158) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 0, 5, 2, 7, 6, 4] = out159) = true) := by decide +kernel

theorem next155 : fastNext 7 [1, 3, 0, 5, 2, 6, 4, 7] = [[[1, 3], [0, 5], [2], [6], [4], [7]], [[1, 3], [0], [5], [2, 6], [4], [7]], [[1], [3], [0, 5], [2, 6], [4], [7]], [[1, 3], [0, 5], [2, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch155.1

theorem checked156 : fastSearch 7 11 [3, 1, 5, 2, 0, 6, 4, 7] = out156 :=
  of_decide_eq_true checkedBatch155.2.1

theorem checked157 : fastSearch 7 11 [1, 3, 5, 2, 0, 4, 7, 6] = out157 :=
  of_decide_eq_true checkedBatch155.2.2.1

theorem checked158 : fastSearch 7 11 [3, 1, 2, 0, 5, 7, 6, 4] = out158 :=
  of_decide_eq_true checkedBatch155.2.2.2.1

theorem checked159 : fastSearch 7 11 [3, 1, 0, 5, 2, 7, 6, 4] = out159 :=
  of_decide_eq_true checkedBatch155.2.2.2.2

end MarkedDeterminantCoverage7
