/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction8
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction8.next160
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out161 : List Schedule := []

def out162 : List Schedule := []

def out163 : List Schedule := []

def out164 : List Schedule := []

private theorem checkedBatch160 :
    (decide (fastNext 5 [1, 0, 2, 4, 6, 5, 3, 7] = [[[1], [0, 2, 4], [6], [5], [3], [7]],
      [[1], [0, 2], [4, 6], [5], [3], [7]],
      [[1], [0], [2, 4, 6], [5], [3], [7]],
      [[1], [0, 2], [4], [6], [5], [3, 7]],
      [[1], [0], [2, 4], [6], [5], [3, 7]],
      [[1], [0], [2], [4, 6], [5], [3, 7]]]) = true) ∧
    (decide (fastSearch 5 12 [1, 4, 2, 0, 6, 5, 3, 7] = out161) = true) ∧
    (decide (fastSearch 5 11 [2, 1, 4, 0, 3, 5, 7, 6] = out162) = true) ∧
    (decide (fastSearch 5 10 [2, 1, 4, 0, 7, 5, 3, 6] = out163) = true) ∧
    (decide (fastSearch 5 10 [2, 1, 0, 7, 4, 5, 3, 6] = out164) = true) := by decide +kernel

theorem next160 : fastNext 5 [1, 0, 2, 4, 6, 5, 3, 7] = [[[1], [0, 2, 4], [6], [5], [3], [7]], [[1], [0, 2], [4, 6], [5], [3], [7]], [[1], [0], [2, 4, 6], [5], [3], [7]], [[1], [0, 2], [4], [6], [5], [3, 7]], [[1], [0], [2, 4], [6], [5], [3, 7]], [[1], [0], [2], [4, 6], [5], [3, 7]]] :=
  of_decide_eq_true checkedBatch160.1

theorem checked161 : fastSearch 5 12 [1, 4, 2, 0, 6, 5, 3, 7] = out161 :=
  of_decide_eq_true checkedBatch160.2.1

theorem checked162 : fastSearch 5 11 [2, 1, 4, 0, 3, 5, 7, 6] = out162 :=
  of_decide_eq_true checkedBatch160.2.2.1

theorem checked163 : fastSearch 5 10 [2, 1, 4, 0, 7, 5, 3, 6] = out163 :=
  of_decide_eq_true checkedBatch160.2.2.2.1

theorem checked164 : fastSearch 5 10 [2, 1, 0, 7, 4, 5, 3, 6] = out164 :=
  of_decide_eq_true checkedBatch160.2.2.2.2

def out165 : List Schedule := []

def out166 : List Schedule := []

def out167 : List Schedule := []

def out168 : List Schedule := []

def out169 : List Schedule := []

private theorem checkedBatch165 :
    (decide (fastSearch 5 10 [1, 2, 7, 4, 0, 5, 3, 6] = out165) = true) ∧
    (decide (fastSearch 5 10 [2, 1, 0, 4, 7, 5, 6, 3] = out166) = true) ∧
    (decide (fastSearch 5 10 [1, 2, 4, 0, 7, 5, 6, 3] = out167) = true) ∧
    (decide (fastSearch 5 10 [1, 2, 0, 7, 4, 5, 6, 3] = out168) = true) ∧
    (decide (fastSearch 5 10 [2, 1, 7, 4, 0, 5, 6, 3] = out169) = true) := by decide +kernel

theorem checked165 : fastSearch 5 10 [1, 2, 7, 4, 0, 5, 3, 6] = out165 :=
  of_decide_eq_true checkedBatch165.1

theorem checked166 : fastSearch 5 10 [2, 1, 0, 4, 7, 5, 6, 3] = out166 :=
  of_decide_eq_true checkedBatch165.2.1

theorem checked167 : fastSearch 5 10 [1, 2, 4, 0, 7, 5, 6, 3] = out167 :=
  of_decide_eq_true checkedBatch165.2.2.1

theorem checked168 : fastSearch 5 10 [1, 2, 0, 7, 4, 5, 6, 3] = out168 :=
  of_decide_eq_true checkedBatch165.2.2.2.1

theorem checked169 : fastSearch 5 10 [2, 1, 7, 4, 0, 5, 6, 3] = out169 :=
  of_decide_eq_true checkedBatch165.2.2.2.2

def out171 : List Schedule := []

def out173 : List Schedule := []

def out174 : List Schedule := []

private theorem checkedBatch170 :
    (decide (fastNext 5 [1, 2, 0, 4, 7, 5, 3, 6] = [[[1, 2], [0, 4], [7], [5], [3], [6]],
      [[1, 2], [0], [4, 7], [5], [3], [6]],
      [[1], [2], [0, 4, 7], [5], [3], [6]],
      [[1, 2], [0], [4], [7], [5], [3, 6]],
      [[1], [2], [0, 4], [7], [5], [3, 6]],
      [[1], [2], [0], [4, 7], [5], [3, 6]],
      [[1, 2], [0, 4, 7], [5], [3, 6]]]) = true) ∧
    (decide (fastSearch 5 11 [2, 1, 4, 0, 7, 5, 3, 6] = out171) = true) ∧
    (decide (fastNext 5 [1, 2, 0, 4, 3, 5, 7, 6] = [[[1, 2], [0, 4], [3], [5], [7], [6]],
      [[1], [2], [0], [4], [3, 5, 7], [6]],
      [[1, 2], [0, 4], [3, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 5 10 [4, 1, 3, 0, 2, 5, 7, 6] = out173) = true) ∧
    (decide (fastSearch 5 10 [1, 4, 0, 3, 7, 5, 2, 6] = out174) = true) := by decide +kernel

theorem next170 : fastNext 5 [1, 2, 0, 4, 7, 5, 3, 6] = [[[1, 2], [0, 4], [7], [5], [3], [6]], [[1, 2], [0], [4, 7], [5], [3], [6]], [[1], [2], [0, 4, 7], [5], [3], [6]], [[1, 2], [0], [4], [7], [5], [3, 6]], [[1], [2], [0, 4], [7], [5], [3, 6]], [[1], [2], [0], [4, 7], [5], [3, 6]], [[1, 2], [0, 4, 7], [5], [3, 6]]] :=
  of_decide_eq_true checkedBatch170.1

theorem checked171 : fastSearch 5 11 [2, 1, 4, 0, 7, 5, 3, 6] = out171 :=
  of_decide_eq_true checkedBatch170.2.1

theorem next172 : fastNext 5 [1, 2, 0, 4, 3, 5, 7, 6] = [[[1, 2], [0, 4], [3], [5], [7], [6]], [[1], [2], [0], [4], [3, 5, 7], [6]], [[1, 2], [0, 4], [3, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch170.2.2.1

theorem checked173 : fastSearch 5 10 [4, 1, 3, 0, 2, 5, 7, 6] = out173 :=
  of_decide_eq_true checkedBatch170.2.2.2.1

theorem checked174 : fastSearch 5 10 [1, 4, 0, 3, 7, 5, 2, 6] = out174 :=
  of_decide_eq_true checkedBatch170.2.2.2.2

def out175 : List Schedule := []

def out177 : List Schedule := []

def out178 : List Schedule := []

def out179 : List Schedule := []

private theorem checkedBatch175 :
    (decide (fastSearch 5 10 [4, 1, 3, 0, 7, 5, 2, 6] = out175) = true) ∧
    (decide (fastNext 5 [1, 4, 0, 3, 2, 5, 7, 6] = [[[1, 4], [0, 3], [2], [5], [7], [6]],
      [[1], [4], [0], [3], [2, 5, 7], [6]],
      [[1, 4], [0, 3], [2, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 5 10 [1, 4, 0, 7, 2, 5, 3, 6] = out177) = true) ∧
    (decide (fastSearch 5 10 [1, 4, 0, 2, 7, 5, 6, 3] = out178) = true) ∧
    (decide (fastSearch 5 10 [1, 0, 4, 7, 2, 5, 6, 3] = out179) = true) := by decide +kernel

theorem checked175 : fastSearch 5 10 [4, 1, 3, 0, 7, 5, 2, 6] = out175 :=
  of_decide_eq_true checkedBatch175.1

theorem next176 : fastNext 5 [1, 4, 0, 3, 2, 5, 7, 6] = [[[1, 4], [0, 3], [2], [5], [7], [6]], [[1], [4], [0], [3], [2, 5, 7], [6]], [[1, 4], [0, 3], [2, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch175.2.1

theorem checked177 : fastSearch 5 10 [1, 4, 0, 7, 2, 5, 3, 6] = out177 :=
  of_decide_eq_true checkedBatch175.2.2.1

theorem checked178 : fastSearch 5 10 [1, 4, 0, 2, 7, 5, 6, 3] = out178 :=
  of_decide_eq_true checkedBatch175.2.2.2.1

theorem checked179 : fastSearch 5 10 [1, 0, 4, 7, 2, 5, 6, 3] = out179 :=
  of_decide_eq_true checkedBatch175.2.2.2.2

end MarkedDeterminantCoverage5
