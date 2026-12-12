/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction9
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction9.checked180
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out180 : List Schedule := []

def out181 : List Schedule := []

def out182 : List Schedule := []

def out184 : List Schedule := []

private theorem checkedBatch180 :
    (decide (fastSearch 0 11 [4, 2, 0, 1, 7, 5, 3, 6] = out180) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 4, 7, 5, 3, 1, 6] = out181) = true) ∧
    (decide (fastSearch 0 11 [4, 2, 0, 7, 5, 3, 1, 6] = out182) = true) ∧
    (decide (fastNext 0 [0, 2, 4, 1, 3, 5, 7, 6] = [[[0], [2, 4], [1, 3], [5], [7], [6]],
      [[0], [2, 4], [1], [3, 5], [7], [6]],
      [[0], [2], [4], [1, 3, 5], [7], [6]],
      [[0, 2], [4], [1, 3, 5], [7], [6]],
      [[0, 2, 4], [1, 3, 5], [7], [6]],
      [[0], [2, 4], [1], [3], [5, 7], [6]],
      [[0], [2], [4], [1, 3], [5, 7], [6]],
      [[0, 2, 4], [1, 3], [5, 7], [6]],
      [[0], [2], [4], [1], [3, 5, 7], [6]],
      [[0, 2], [4], [1], [3, 5, 7], [6]],
      [[0, 2, 4], [1], [3, 5, 7], [6]],
      [[0, 2], [4], [1, 3, 5, 7], [6]],
      [[0, 2, 4], [1, 3, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 5, 4, 1, 3, 7, 6] = out184) = true) := by decide +kernel

theorem checked180 : fastSearch 0 11 [4, 2, 0, 1, 7, 5, 3, 6] = out180 :=
  of_decide_eq_true checkedBatch180.1

theorem checked181 : fastSearch 0 11 [2, 0, 4, 7, 5, 3, 1, 6] = out181 :=
  of_decide_eq_true checkedBatch180.2.1

theorem checked182 : fastSearch 0 11 [4, 2, 0, 7, 5, 3, 1, 6] = out182 :=
  of_decide_eq_true checkedBatch180.2.2.1

theorem next183 : fastNext 0 [0, 2, 4, 1, 3, 5, 7, 6] = [[[0], [2, 4], [1, 3], [5], [7], [6]], [[0], [2, 4], [1], [3, 5], [7], [6]], [[0], [2], [4], [1, 3, 5], [7], [6]], [[0, 2], [4], [1, 3, 5], [7], [6]], [[0, 2, 4], [1, 3, 5], [7], [6]], [[0], [2, 4], [1], [3], [5, 7], [6]], [[0], [2], [4], [1, 3], [5, 7], [6]], [[0, 2, 4], [1, 3], [5, 7], [6]], [[0], [2], [4], [1], [3, 5, 7], [6]], [[0, 2], [4], [1], [3, 5, 7], [6]], [[0, 2, 4], [1], [3, 5, 7], [6]], [[0, 2], [4], [1, 3, 5, 7], [6]], [[0, 2, 4], [1, 3, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch180.2.2.2.1

theorem checked184 : fastSearch 0 11 [0, 2, 5, 4, 1, 3, 7, 6] = out184 :=
  of_decide_eq_true checkedBatch180.2.2.2.2

def out185 : List Schedule := []

def out186 : List Schedule := []

def out187 : List Schedule := []

def out188 : List Schedule := []

def out189 : List Schedule := []

private theorem checkedBatch185 :
    (decide (fastSearch 0 11 [2, 0, 5, 4, 1, 3, 7, 6] = out185) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 2, 1, 7, 5, 3, 6] = out186) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 4, 7, 5, 1, 3, 6] = out187) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 4, 7, 5, 1, 3, 6] = out188) = true) ∧
    (decide (fastSearch 0 10 [4, 2, 0, 7, 5, 1, 3, 6] = out189) = true) := by decide +kernel

theorem checked185 : fastSearch 0 11 [2, 0, 5, 4, 1, 3, 7, 6] = out185 :=
  of_decide_eq_true checkedBatch185.1

theorem checked186 : fastSearch 0 10 [0, 4, 2, 1, 7, 5, 3, 6] = out186 :=
  of_decide_eq_true checkedBatch185.2.1

theorem checked187 : fastSearch 0 10 [0, 2, 4, 7, 5, 1, 3, 6] = out187 :=
  of_decide_eq_true checkedBatch185.2.2.1

theorem checked188 : fastSearch 0 10 [2, 0, 4, 7, 5, 1, 3, 6] = out188 :=
  of_decide_eq_true checkedBatch185.2.2.2.1

theorem checked189 : fastSearch 0 10 [4, 2, 0, 7, 5, 1, 3, 6] = out189 :=
  of_decide_eq_true checkedBatch185.2.2.2.2

def out190 : List Schedule := []

def out191 : List Schedule := []

def out192 : List Schedule := []

def out193 : List Schedule := []

def out194 : List Schedule := []

private theorem checkedBatch190 :
    (decide (fastSearch 0 10 [0, 4, 2, 1, 5, 7, 6, 3] = out190) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 4, 5, 1, 7, 6, 3] = out191) = true) ∧
    (decide (fastSearch 0 10 [4, 2, 0, 5, 1, 7, 6, 3] = out192) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 4, 1, 7, 5, 6, 3] = out193) = true) ∧
    (decide (fastSearch 0 10 [4, 2, 0, 1, 7, 5, 6, 3] = out194) = true) := by decide +kernel

theorem checked190 : fastSearch 0 10 [0, 4, 2, 1, 5, 7, 6, 3] = out190 :=
  of_decide_eq_true checkedBatch190.1

theorem checked191 : fastSearch 0 10 [0, 2, 4, 5, 1, 7, 6, 3] = out191 :=
  of_decide_eq_true checkedBatch190.2.1

theorem checked192 : fastSearch 0 10 [4, 2, 0, 5, 1, 7, 6, 3] = out192 :=
  of_decide_eq_true checkedBatch190.2.2.1

theorem checked193 : fastSearch 0 10 [0, 2, 4, 1, 7, 5, 6, 3] = out193 :=
  of_decide_eq_true checkedBatch190.2.2.2.1

theorem checked194 : fastSearch 0 10 [4, 2, 0, 1, 7, 5, 6, 3] = out194 :=
  of_decide_eq_true checkedBatch190.2.2.2.2

def out195 : List Schedule := []

def out196 : List Schedule := []

def out198 : List Schedule := []

def out199 : List Schedule := []

private theorem checkedBatch195 :
    (decide (fastSearch 0 10 [0, 4, 2, 7, 5, 1, 6, 3] = out195) = true) ∧
    (decide (fastSearch 0 10 [4, 2, 0, 7, 5, 1, 6, 3] = out196) = true) ∧
    (decide (fastNext 0 [0, 2, 4, 1, 5, 7, 3, 6] = [[[0], [2, 4], [1, 5], [7], [3], [6]],
      [[0], [2, 4], [1], [5, 7], [3], [6]],
      [[0], [2], [4], [1, 5, 7], [3], [6]],
      [[0, 2], [4], [1, 5, 7], [3], [6]],
      [[0, 2, 4], [1, 5, 7], [3], [6]],
      [[0], [2, 4], [1], [5], [7], [3, 6]],
      [[0], [2], [4], [1, 5], [7], [3, 6]],
      [[0, 2, 4], [1, 5], [7], [3, 6]],
      [[0], [2], [4], [1], [5, 7], [3, 6]],
      [[0, 2, 4], [1], [5, 7], [3, 6]],
      [[0], [2, 4], [1, 5, 7], [3, 6]],
      [[0, 2, 4], [1, 5, 7], [3, 6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 5, 1, 7, 4, 3, 6] = out198) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 5, 1, 4, 7, 6, 3] = out199) = true) := by decide +kernel

theorem checked195 : fastSearch 0 10 [0, 4, 2, 7, 5, 1, 6, 3] = out195 :=
  of_decide_eq_true checkedBatch195.1

theorem checked196 : fastSearch 0 10 [4, 2, 0, 7, 5, 1, 6, 3] = out196 :=
  of_decide_eq_true checkedBatch195.2.1

theorem next197 : fastNext 0 [0, 2, 4, 1, 5, 7, 3, 6] = [[[0], [2, 4], [1, 5], [7], [3], [6]], [[0], [2, 4], [1], [5, 7], [3], [6]], [[0], [2], [4], [1, 5, 7], [3], [6]], [[0, 2], [4], [1, 5, 7], [3], [6]], [[0, 2, 4], [1, 5, 7], [3], [6]], [[0], [2, 4], [1], [5], [7], [3, 6]], [[0], [2], [4], [1, 5], [7], [3, 6]], [[0, 2, 4], [1, 5], [7], [3, 6]], [[0], [2], [4], [1], [5, 7], [3, 6]], [[0, 2, 4], [1], [5, 7], [3, 6]], [[0], [2, 4], [1, 5, 7], [3, 6]], [[0, 2, 4], [1, 5, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch195.2.2.1

theorem checked198 : fastSearch 0 10 [0, 2, 5, 1, 7, 4, 3, 6] = out198 :=
  of_decide_eq_true checkedBatch195.2.2.2.1

theorem checked199 : fastSearch 0 10 [0, 2, 5, 1, 4, 7, 6, 3] = out199 :=
  of_decide_eq_true checkedBatch195.2.2.2.2

end MarkedDeterminantCoverage0
