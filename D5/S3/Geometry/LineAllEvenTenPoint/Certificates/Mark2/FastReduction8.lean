/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction8
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction8.checked160
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out160 : List Schedule := []

def out161 : List Schedule := []

def out162 : List Schedule := []

def out164 : List Schedule := []

private theorem checkedBatch160 :
    (decide (fastSearch 2 11 [0, 2, 5, 1, 6, 4, 7, 3] = out160) = true) ∧
    (decide (fastSearch 2 11 [5, 2, 0, 1, 6, 4, 7, 3] = out161) = true) ∧
    (decide (fastSearch 2 11 [5, 2, 0, 6, 4, 1, 7, 3] = out162) = true) ∧
    (decide (fastNext 2 [0, 2, 5, 1, 4, 6, 3, 7] = [[[0, 2, 5], [1], [4], [6], [3], [7]],
      [[0], [2], [5], [1, 4, 6], [3], [7]],
      [[0, 2], [5], [1, 4, 6], [3], [7]],
      [[0], [2, 5], [1, 4, 6], [3], [7]],
      [[0, 2, 5], [1, 4, 6], [3], [7]],
      [[0], [2], [5], [1, 4], [6], [3, 7]],
      [[0, 2, 5], [1, 4], [6], [3, 7]],
      [[0], [2], [5], [1], [4, 6], [3, 7]],
      [[0, 2, 5], [1], [4, 6], [3, 7]],
      [[0, 2, 5], [1, 4, 6], [3, 7]]]) = true) ∧
    (decide (fastSearch 2 12 [0, 2, 5, 1, 4, 3, 7, 6] = out164) = true) := by decide +kernel

theorem checked160 : fastSearch 2 11 [0, 2, 5, 1, 6, 4, 7, 3] = out160 :=
  of_decide_eq_true checkedBatch160.1

theorem checked161 : fastSearch 2 11 [5, 2, 0, 1, 6, 4, 7, 3] = out161 :=
  of_decide_eq_true checkedBatch160.2.1

theorem checked162 : fastSearch 2 11 [5, 2, 0, 6, 4, 1, 7, 3] = out162 :=
  of_decide_eq_true checkedBatch160.2.2.1

theorem next163 : fastNext 2 [0, 2, 5, 1, 4, 6, 3, 7] = [[[0, 2, 5], [1], [4], [6], [3], [7]], [[0], [2], [5], [1, 4, 6], [3], [7]], [[0, 2], [5], [1, 4, 6], [3], [7]], [[0], [2, 5], [1, 4, 6], [3], [7]], [[0, 2, 5], [1, 4, 6], [3], [7]], [[0], [2], [5], [1, 4], [6], [3, 7]], [[0, 2, 5], [1, 4], [6], [3, 7]], [[0], [2], [5], [1], [4, 6], [3, 7]], [[0, 2, 5], [1], [4, 6], [3, 7]], [[0, 2, 5], [1, 4, 6], [3, 7]]] :=
  of_decide_eq_true checkedBatch160.2.2.2.1

theorem checked164 : fastSearch 2 12 [0, 2, 5, 1, 4, 3, 7, 6] = out164 :=
  of_decide_eq_true checkedBatch160.2.2.2.2

def out165 : List Schedule := []

def out167 : List Schedule := []

def out168 : List Schedule := []

def out169 : List Schedule := []

private theorem checkedBatch165 :
    (decide (fastSearch 2 12 [2, 0, 1, 5, 4, 7, 6, 3] = out165) = true) ∧
    (decide (fastNext 2 [0, 2, 1, 5, 4, 3, 6, 7] = [[[0], [2], [1, 5], [4], [3, 6], [7]],
      [[0], [2], [1, 5], [4], [3], [6, 7]],
      [[0], [2], [1], [5], [4], [3, 6, 7]],
      [[0, 2], [1], [5], [4], [3, 6, 7]]]) = true) ∧
    (decide (fastSearch 2 11 [2, 5, 1, 4, 0, 6, 3, 7] = out167) = true) ∧
    (decide (fastSearch 2 11 [2, 5, 1, 0, 6, 4, 3, 7] = out168) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 5, 6, 4, 0, 3, 7] = out169) = true) := by decide +kernel

theorem checked165 : fastSearch 2 12 [2, 0, 1, 5, 4, 7, 6, 3] = out165 :=
  of_decide_eq_true checkedBatch165.1

theorem next166 : fastNext 2 [0, 2, 1, 5, 4, 3, 6, 7] = [[[0], [2], [1, 5], [4], [3, 6], [7]], [[0], [2], [1, 5], [4], [3], [6, 7]], [[0], [2], [1], [5], [4], [3, 6, 7]], [[0, 2], [1], [5], [4], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch165.2.1

theorem checked167 : fastSearch 2 11 [2, 5, 1, 4, 0, 6, 3, 7] = out167 :=
  of_decide_eq_true checkedBatch165.2.2.1

theorem checked168 : fastSearch 2 11 [2, 5, 1, 0, 6, 4, 3, 7] = out168 :=
  of_decide_eq_true checkedBatch165.2.2.2.1

theorem checked169 : fastSearch 2 11 [2, 1, 5, 6, 4, 0, 3, 7] = out169 :=
  of_decide_eq_true checkedBatch165.2.2.2.2

def out170 : List Schedule := []

def out171 : List Schedule := []

def out172 : List Schedule := []

def out173 : List Schedule := []

private theorem checkedBatch170 :
    (decide (fastSearch 2 11 [2, 5, 1, 0, 4, 6, 7, 3] = out170) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 5, 4, 0, 6, 7, 3] = out171) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 5, 0, 6, 4, 7, 3] = out172) = true) ∧
    (decide (fastSearch 2 11 [2, 5, 1, 6, 4, 0, 7, 3] = out173) = true) ∧
    (decide (fastNext 2 [2, 1, 5, 0, 4, 6, 3, 7] = [[[2], [1, 5], [0, 4], [6], [3], [7]],
      [[2], [1, 5], [0], [4, 6], [3], [7]],
      [[2], [1], [5], [0, 4, 6], [3], [7]],
      [[2], [1, 5], [0], [4], [6], [3, 7]],
      [[2], [1], [5], [0, 4], [6], [3, 7]],
      [[2], [1], [5], [0], [4, 6], [3, 7]],
      [[2], [1, 5], [0, 4, 6], [3, 7]]]) = true) := by decide +kernel

theorem checked170 : fastSearch 2 11 [2, 5, 1, 0, 4, 6, 7, 3] = out170 :=
  of_decide_eq_true checkedBatch170.1

theorem checked171 : fastSearch 2 11 [2, 1, 5, 4, 0, 6, 7, 3] = out171 :=
  of_decide_eq_true checkedBatch170.2.1

theorem checked172 : fastSearch 2 11 [2, 1, 5, 0, 6, 4, 7, 3] = out172 :=
  of_decide_eq_true checkedBatch170.2.2.1

theorem checked173 : fastSearch 2 11 [2, 5, 1, 6, 4, 0, 7, 3] = out173 :=
  of_decide_eq_true checkedBatch170.2.2.2.1

theorem next174 : fastNext 2 [2, 1, 5, 0, 4, 6, 3, 7] = [[[2], [1, 5], [0, 4], [6], [3], [7]], [[2], [1, 5], [0], [4, 6], [3], [7]], [[2], [1], [5], [0, 4, 6], [3], [7]], [[2], [1, 5], [0], [4], [6], [3, 7]], [[2], [1], [5], [0, 4], [6], [3, 7]], [[2], [1], [5], [0], [4, 6], [3, 7]], [[2], [1, 5], [0, 4, 6], [3, 7]]] :=
  of_decide_eq_true checkedBatch170.2.2.2.2

def out175 : List Schedule := []

def out176 : List Schedule := []

def out177 : List Schedule := []

private theorem checkedBatch175 :
    (decide (fastSearch 2 11 [2, 5, 1, 4, 0, 3, 7, 6] = out175) = true) ∧
    (decide (fastSearch 2 11 [2, 5, 1, 0, 4, 7, 3, 6] = out176) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 5, 4, 0, 7, 3, 6] = out177) = true) ∧
    (decide (fastNext 2 [2, 1, 5, 0, 4, 3, 7, 6] = [[[2], [1, 5], [0, 4], [3], [7], [6]],
      [[2], [1, 5], [0], [4], [3, 7], [6]],
      [[2], [1], [5], [0, 4], [3, 7], [6]]]) = true) ∧
    (decide (fastNext 2 [2, 1, 0, 5, 4, 3, 6, 7] = [[[2], [1], [0, 5], [4], [3, 6], [7]],
      [[2], [1], [0, 5], [4], [3], [6, 7]],
      [[2], [1], [0], [5], [4], [3, 6, 7]]]) = true) := by decide +kernel

theorem checked175 : fastSearch 2 11 [2, 5, 1, 4, 0, 3, 7, 6] = out175 :=
  of_decide_eq_true checkedBatch175.1

theorem checked176 : fastSearch 2 11 [2, 5, 1, 0, 4, 7, 3, 6] = out176 :=
  of_decide_eq_true checkedBatch175.2.1

theorem checked177 : fastSearch 2 11 [2, 1, 5, 4, 0, 7, 3, 6] = out177 :=
  of_decide_eq_true checkedBatch175.2.2.1

theorem next178 : fastNext 2 [2, 1, 5, 0, 4, 3, 7, 6] = [[[2], [1, 5], [0, 4], [3], [7], [6]], [[2], [1, 5], [0], [4], [3, 7], [6]], [[2], [1], [5], [0, 4], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch175.2.2.2.1

theorem next179 : fastNext 2 [2, 1, 0, 5, 4, 3, 6, 7] = [[[2], [1], [0, 5], [4], [3, 6], [7]], [[2], [1], [0, 5], [4], [3], [6, 7]], [[2], [1], [0], [5], [4], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch175.2.2.2.2

end MarkedDeterminantCoverage2
