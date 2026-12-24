/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction8
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction8.checked160
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out160 : List Schedule := []

def out162 : List Schedule := []

def out163 : List Schedule := []

def out164 : List Schedule := []

private theorem checkedBatch160 :
    (decide (fastSearch 0 11 [0, 2, 1, 6, 4, 5, 7, 3] = out160) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 4, 6, 5, 3, 7] = [[[0], [2], [1, 4, 6], [5], [3], [7]],
      [[0, 2], [1, 4, 6], [5], [3], [7]],
      [[0], [2], [1, 4], [6], [5], [3, 7]],
      [[0], [2], [1], [4, 6], [5], [3, 7]]]) = true) ∧
    (decide (fastSearch 0 12 [2, 0, 1, 4, 6, 5, 3, 7] = out162) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 2, 3, 1, 5, 7, 6] = out163) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 4, 5, 3, 1, 7, 6] = out164) = true) := by decide +kernel

theorem checked160 : fastSearch 0 11 [0, 2, 1, 6, 4, 5, 7, 3] = out160 :=
  of_decide_eq_true checkedBatch160.1

theorem next161 : fastNext 0 [0, 2, 1, 4, 6, 5, 3, 7] = [[[0], [2], [1, 4, 6], [5], [3], [7]], [[0, 2], [1, 4, 6], [5], [3], [7]], [[0], [2], [1, 4], [6], [5], [3, 7]], [[0], [2], [1], [4, 6], [5], [3, 7]]] :=
  of_decide_eq_true checkedBatch160.2.1

theorem checked162 : fastSearch 0 12 [2, 0, 1, 4, 6, 5, 3, 7] = out162 :=
  of_decide_eq_true checkedBatch160.2.2.1

theorem checked163 : fastSearch 0 11 [0, 4, 2, 3, 1, 5, 7, 6] = out163 :=
  of_decide_eq_true checkedBatch160.2.2.2.1

theorem checked164 : fastSearch 0 11 [0, 2, 4, 5, 3, 1, 7, 6] = out164 :=
  of_decide_eq_true checkedBatch160.2.2.2.2

def out165 : List Schedule := []

def out166 : List Schedule := []

def out167 : List Schedule := []

def out168 : List Schedule := []

def out169 : List Schedule := []

private theorem checkedBatch165 :
    (decide (fastSearch 0 11 [2, 0, 4, 5, 3, 1, 7, 6] = out165) = true) ∧
    (decide (fastSearch 0 11 [4, 2, 0, 5, 3, 1, 7, 6] = out166) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 2, 1, 3, 7, 5, 6] = out167) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 2, 3, 7, 1, 5, 6] = out168) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 2, 3, 1, 7, 6, 5] = out169) = true) := by decide +kernel

theorem checked165 : fastSearch 0 11 [2, 0, 4, 5, 3, 1, 7, 6] = out165 :=
  of_decide_eq_true checkedBatch165.1

theorem checked166 : fastSearch 0 11 [4, 2, 0, 5, 3, 1, 7, 6] = out166 :=
  of_decide_eq_true checkedBatch165.2.1

theorem checked167 : fastSearch 0 11 [0, 4, 2, 1, 3, 7, 5, 6] = out167 :=
  of_decide_eq_true checkedBatch165.2.2.1

theorem checked168 : fastSearch 0 10 [0, 4, 2, 3, 7, 1, 5, 6] = out168 :=
  of_decide_eq_true checkedBatch165.2.2.2.1

theorem checked169 : fastSearch 0 10 [0, 4, 2, 3, 1, 7, 6, 5] = out169 :=
  of_decide_eq_true checkedBatch165.2.2.2.2

def out170 : List Schedule := []

def out171 : List Schedule := []

def out173 : List Schedule := []

def out174 : List Schedule := []

private theorem checkedBatch170 :
    (decide (fastSearch 0 10 [0, 2, 4, 3, 7, 1, 6, 5] = out170) = true) ∧
    (decide (fastSearch 0 10 [4, 2, 0, 3, 7, 1, 6, 5] = out171) = true) ∧
    (decide (fastNext 0 [0, 2, 4, 3, 1, 7, 5, 6] = [[[0], [2, 4], [3], [1, 7], [5], [6]],
      [[0], [2, 4], [3], [1], [7], [5, 6]],
      [[0], [2], [4], [3], [1, 7], [5, 6]],
      [[0, 2, 4], [3], [1, 7], [5, 6]]]) = true) ∧
    (decide (fastSearch 0 11 [4, 2, 0, 3, 1, 7, 5, 6] = out173) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 2, 7, 1, 5, 3, 6] = out174) = true) := by decide +kernel

theorem checked170 : fastSearch 0 10 [0, 2, 4, 3, 7, 1, 6, 5] = out170 :=
  of_decide_eq_true checkedBatch170.1

theorem checked171 : fastSearch 0 10 [4, 2, 0, 3, 7, 1, 6, 5] = out171 :=
  of_decide_eq_true checkedBatch170.2.1

theorem next172 : fastNext 0 [0, 2, 4, 3, 1, 7, 5, 6] = [[[0], [2, 4], [3], [1, 7], [5], [6]], [[0], [2, 4], [3], [1], [7], [5, 6]], [[0], [2], [4], [3], [1, 7], [5, 6]], [[0, 2, 4], [3], [1, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch170.2.2.1

theorem checked173 : fastSearch 0 11 [4, 2, 0, 3, 1, 7, 5, 6] = out173 :=
  of_decide_eq_true checkedBatch170.2.2.2.1

theorem checked174 : fastSearch 0 10 [0, 4, 2, 7, 1, 5, 3, 6] = out174 :=
  of_decide_eq_true checkedBatch170.2.2.2.2

def out175 : List Schedule := []

def out176 : List Schedule := []

def out177 : List Schedule := []

def out179 : List Schedule := []

private theorem checkedBatch175 :
    (decide (fastSearch 0 10 [0, 4, 2, 1, 7, 5, 6, 3] = out175) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 4, 7, 1, 5, 6, 3] = out176) = true) ∧
    (decide (fastSearch 0 10 [4, 2, 0, 7, 1, 5, 6, 3] = out177) = true) ∧
    (decide (fastNext 0 [0, 2, 4, 1, 7, 5, 3, 6] = [[[0], [2, 4], [1, 7], [5], [3], [6]],
      [[0], [2, 4], [1], [7], [5], [3, 6]],
      [[0], [2], [4], [1, 7], [5], [3, 6]],
      [[0, 2, 4], [1, 7], [5], [3, 6]]]) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 4, 1, 7, 5, 3, 6] = out179) = true) := by decide +kernel

theorem checked175 : fastSearch 0 10 [0, 4, 2, 1, 7, 5, 6, 3] = out175 :=
  of_decide_eq_true checkedBatch175.1

theorem checked176 : fastSearch 0 10 [0, 2, 4, 7, 1, 5, 6, 3] = out176 :=
  of_decide_eq_true checkedBatch175.2.1

theorem checked177 : fastSearch 0 10 [4, 2, 0, 7, 1, 5, 6, 3] = out177 :=
  of_decide_eq_true checkedBatch175.2.2.1

theorem next178 : fastNext 0 [0, 2, 4, 1, 7, 5, 3, 6] = [[[0], [2, 4], [1, 7], [5], [3], [6]], [[0], [2, 4], [1], [7], [5], [3, 6]], [[0], [2], [4], [1, 7], [5], [3, 6]], [[0, 2, 4], [1, 7], [5], [3, 6]]] :=
  of_decide_eq_true checkedBatch175.2.2.2.1

theorem checked179 : fastSearch 0 11 [2, 0, 4, 1, 7, 5, 3, 6] = out179 :=
  of_decide_eq_true checkedBatch175.2.2.2.2

end MarkedDeterminantCoverage0
