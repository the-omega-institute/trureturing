/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction8
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction8.checked160
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out160 : List Schedule := []

def out161 : List Schedule := []

def out163 : List Schedule := []

def out164 : List Schedule := []

private theorem checkedBatch160 :
    (decide (fastSearch 7 11 [1, 3, 5, 2, 0, 7, 6, 4] = out160) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 5, 2, 0, 7, 6, 4] = out161) = true) ∧
    (decide (fastNext 7 [1, 3, 0, 2, 5, 4, 6, 7] = [[[1, 3], [0, 2], [5], [4], [6], [7]],
      [[1, 3], [0], [2, 5], [4], [6], [7]],
      [[1], [3], [0, 2, 5], [4], [6], [7]],
      [[1, 3], [0], [2], [5], [4, 6], [7]],
      [[1], [3], [0, 2], [5], [4, 6], [7]],
      [[1], [3], [0], [2, 5], [4, 6], [7]],
      [[1, 3], [0, 2, 5], [4, 6], [7]],
      [[1], [3], [0, 2, 5], [4], [6, 7]],
      [[1, 3], [0, 2], [5], [4, 6, 7]],
      [[1, 3], [0], [2, 5], [4, 6, 7]],
      [[1], [3], [0, 2, 5], [4, 6, 7]],
      [[1, 3], [0, 2, 5], [4, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [1, 5, 3, 0, 4, 2, 6, 7] = out163) = true) ∧
    (decide (fastSearch 7 11 [1, 3, 0, 5, 4, 6, 2, 7] = out164) = true) := by decide +kernel

theorem checked160 : fastSearch 7 11 [1, 3, 5, 2, 0, 7, 6, 4] = out160 :=
  of_decide_eq_true checkedBatch160.1

theorem checked161 : fastSearch 7 11 [3, 1, 5, 2, 0, 7, 6, 4] = out161 :=
  of_decide_eq_true checkedBatch160.2.1

theorem next162 : fastNext 7 [1, 3, 0, 2, 5, 4, 6, 7] = [[[1, 3], [0, 2], [5], [4], [6], [7]], [[1, 3], [0], [2, 5], [4], [6], [7]], [[1], [3], [0, 2, 5], [4], [6], [7]], [[1, 3], [0], [2], [5], [4, 6], [7]], [[1], [3], [0, 2], [5], [4, 6], [7]], [[1], [3], [0], [2, 5], [4, 6], [7]], [[1, 3], [0, 2, 5], [4, 6], [7]], [[1], [3], [0, 2, 5], [4], [6, 7]], [[1, 3], [0, 2], [5], [4, 6, 7]], [[1, 3], [0], [2, 5], [4, 6, 7]], [[1], [3], [0, 2, 5], [4, 6, 7]], [[1, 3], [0, 2, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch160.2.2.1

theorem checked163 : fastSearch 7 11 [1, 5, 3, 0, 4, 2, 6, 7] = out163 :=
  of_decide_eq_true checkedBatch160.2.2.2.1

theorem checked164 : fastSearch 7 11 [1, 3, 0, 5, 4, 6, 2, 7] = out164 :=
  of_decide_eq_true checkedBatch160.2.2.2.2

def out165 : List Schedule := []

def out166 : List Schedule := []

def out167 : List Schedule := []

def out169 : List Schedule := []

private theorem checkedBatch165 :
    (decide (fastSearch 7 11 [1, 0, 5, 3, 4, 6, 2, 7] = out165) = true) ∧
    (decide (fastSearch 7 11 [1, 5, 3, 0, 4, 2, 7, 6] = out166) = true) ∧
    (decide (fastSearch 7 11 [1, 5, 3, 0, 4, 7, 6, 2] = out167) = true) ∧
    (decide (fastNext 7 [1, 0, 3, 5, 4, 2, 6, 7] = [[[1], [0, 3, 5], [4], [2], [6], [7]],
      [[1], [0, 3], [5], [4], [2, 6], [7]],
      [[1], [0], [3, 5], [4], [2, 6], [7]],
      [[1], [0, 3, 5], [4], [2], [6, 7]],
      [[1], [0, 3, 5], [4], [2, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 2, 0, 4, 6, 5, 7] = out169) = true) := by decide +kernel

theorem checked165 : fastSearch 7 11 [1, 0, 5, 3, 4, 6, 2, 7] = out165 :=
  of_decide_eq_true checkedBatch165.1

theorem checked166 : fastSearch 7 11 [1, 5, 3, 0, 4, 2, 7, 6] = out166 :=
  of_decide_eq_true checkedBatch165.2.1

theorem checked167 : fastSearch 7 11 [1, 5, 3, 0, 4, 7, 6, 2] = out167 :=
  of_decide_eq_true checkedBatch165.2.2.1

theorem next168 : fastNext 7 [1, 0, 3, 5, 4, 2, 6, 7] = [[[1], [0, 3, 5], [4], [2], [6], [7]], [[1], [0, 3], [5], [4], [2, 6], [7]], [[1], [0], [3, 5], [4], [2, 6], [7]], [[1], [0, 3, 5], [4], [2], [6, 7]], [[1], [0, 3, 5], [4], [2, 6, 7]]] :=
  of_decide_eq_true checkedBatch165.2.2.2.1

theorem checked169 : fastSearch 7 11 [3, 1, 2, 0, 4, 6, 5, 7] = out169 :=
  of_decide_eq_true checkedBatch165.2.2.2.2

def out170 : List Schedule := []

def out171 : List Schedule := []

def out172 : List Schedule := []

def out173 : List Schedule := []

def out174 : List Schedule := []

private theorem checkedBatch170 :
    (decide (fastSearch 7 11 [1, 3, 4, 2, 0, 6, 5, 7] = out170) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 0, 2, 6, 4, 5, 7] = out171) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 2, 6, 0, 4, 5, 7] = out172) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 2, 0, 6, 5, 4, 7] = out173) = true) ∧
    (decide (fastSearch 7 10 [1, 3, 2, 6, 0, 5, 4, 7] = out174) = true) := by decide +kernel

theorem checked170 : fastSearch 7 11 [1, 3, 4, 2, 0, 6, 5, 7] = out170 :=
  of_decide_eq_true checkedBatch170.1

theorem checked171 : fastSearch 7 11 [3, 1, 0, 2, 6, 4, 5, 7] = out171 :=
  of_decide_eq_true checkedBatch170.2.1

theorem checked172 : fastSearch 7 10 [3, 1, 2, 6, 0, 4, 5, 7] = out172 :=
  of_decide_eq_true checkedBatch170.2.2.1

theorem checked173 : fastSearch 7 10 [3, 1, 2, 0, 6, 5, 4, 7] = out173 :=
  of_decide_eq_true checkedBatch170.2.2.2.1

theorem checked174 : fastSearch 7 10 [1, 3, 2, 6, 0, 5, 4, 7] = out174 :=
  of_decide_eq_true checkedBatch170.2.2.2.2

def out175 : List Schedule := []

def out177 : List Schedule := []

def out178 : List Schedule := []

def out179 : List Schedule := []

private theorem checkedBatch175 :
    (decide (fastSearch 7 10 [3, 1, 2, 6, 0, 7, 5, 4] = out175) = true) ∧
    (decide (fastNext 7 [1, 3, 2, 0, 6, 4, 5, 7] = [[[1, 3], [2], [0, 6], [4], [5], [7]],
      [[1, 3], [2], [0], [6], [4, 5], [7]],
      [[1], [3], [2], [0, 6], [4, 5], [7]],
      [[1, 3], [2], [0, 6], [4, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 6, 0, 4, 2, 5, 7] = out177) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 0, 6, 4, 5, 2, 7] = out178) = true) ∧
    (decide (fastSearch 7 10 [1, 3, 6, 0, 4, 5, 2, 7] = out179) = true) := by decide +kernel

theorem checked175 : fastSearch 7 10 [3, 1, 2, 6, 0, 7, 5, 4] = out175 :=
  of_decide_eq_true checkedBatch175.1

theorem next176 : fastNext 7 [1, 3, 2, 0, 6, 4, 5, 7] = [[[1, 3], [2], [0, 6], [4], [5], [7]], [[1, 3], [2], [0], [6], [4, 5], [7]], [[1], [3], [2], [0, 6], [4, 5], [7]], [[1, 3], [2], [0, 6], [4, 5, 7]]] :=
  of_decide_eq_true checkedBatch175.2.1

theorem checked177 : fastSearch 7 10 [3, 1, 6, 0, 4, 2, 5, 7] = out177 :=
  of_decide_eq_true checkedBatch175.2.2.1

theorem checked178 : fastSearch 7 10 [3, 1, 0, 6, 4, 5, 2, 7] = out178 :=
  of_decide_eq_true checkedBatch175.2.2.2.1

theorem checked179 : fastSearch 7 10 [1, 3, 6, 0, 4, 5, 2, 7] = out179 :=
  of_decide_eq_true checkedBatch175.2.2.2.2

end MarkedDeterminantCoverage7
