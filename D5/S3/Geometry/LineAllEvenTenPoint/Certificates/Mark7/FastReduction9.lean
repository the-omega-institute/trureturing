/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction9
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction9.checked180
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out180 : List Schedule := []

def out182 : List Schedule := []

def out183 : List Schedule := []

def out184 : List Schedule := []

private theorem checkedBatch180 :
    (decide (fastSearch 7 10 [3, 1, 6, 0, 4, 7, 5, 2] = out180) = true) ∧
    (decide (fastNext 7 [1, 3, 0, 6, 4, 2, 5, 7] = [[[1, 3], [0, 6], [4], [2], [5], [7]],
      [[1, 3], [0], [6], [4], [2, 5], [7]],
      [[1], [3], [0, 6], [4], [2, 5], [7]],
      [[1, 3], [0, 6], [4], [2, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [1, 3, 4, 2, 0, 6, 7, 5] = out182) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 2, 0, 6, 4, 7, 5] = out183) = true) ∧
    (decide (fastSearch 7 11 [1, 3, 0, 6, 4, 2, 7, 5] = out184) = true) := by decide +kernel

theorem checked180 : fastSearch 7 10 [3, 1, 6, 0, 4, 7, 5, 2] = out180 :=
  of_decide_eq_true checkedBatch180.1

theorem next181 : fastNext 7 [1, 3, 0, 6, 4, 2, 5, 7] = [[[1, 3], [0, 6], [4], [2], [5], [7]], [[1, 3], [0], [6], [4], [2, 5], [7]], [[1], [3], [0, 6], [4], [2, 5], [7]], [[1, 3], [0, 6], [4], [2, 5, 7]]] :=
  of_decide_eq_true checkedBatch180.2.1

theorem checked182 : fastSearch 7 11 [1, 3, 4, 2, 0, 6, 7, 5] = out182 :=
  of_decide_eq_true checkedBatch180.2.2.1

theorem checked183 : fastSearch 7 11 [3, 1, 2, 0, 6, 4, 7, 5] = out183 :=
  of_decide_eq_true checkedBatch180.2.2.2.1

theorem checked184 : fastSearch 7 11 [1, 3, 0, 6, 4, 2, 7, 5] = out184 :=
  of_decide_eq_true checkedBatch180.2.2.2.2

def out185 : List Schedule := []

def out186 : List Schedule := []

def out188 : List Schedule := []

def out189 : List Schedule := []

private theorem checkedBatch185 :
    (decide (fastSearch 7 11 [1, 3, 6, 4, 2, 0, 7, 5] = out185) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 6, 4, 2, 0, 7, 5] = out186) = true) ∧
    (decide (fastNext 7 [1, 3, 0, 2, 4, 6, 5, 7] = [[[1, 3], [0, 2], [4], [6], [5], [7]],
      [[1, 3], [0], [2, 4], [6], [5], [7]],
      [[1], [3], [0, 2, 4], [6], [5], [7]],
      [[1, 3], [0], [2], [4, 6], [5], [7]],
      [[1], [3], [0, 2], [4, 6], [5], [7]],
      [[1], [3], [0], [2, 4, 6], [5], [7]],
      [[1], [3], [0, 2, 4], [6], [5, 7]],
      [[1, 3], [0, 2], [4, 6], [5, 7]],
      [[1], [3], [0], [2, 4, 6], [5, 7]],
      [[1], [3], [0, 2, 4, 6], [5, 7]],
      [[1, 3], [0, 2, 4, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [1, 4, 3, 0, 2, 6, 5, 7] = out188) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 0, 6, 4, 2, 5, 7] = out189) = true) := by decide +kernel

theorem checked185 : fastSearch 7 11 [1, 3, 6, 4, 2, 0, 7, 5] = out185 :=
  of_decide_eq_true checkedBatch185.1

theorem checked186 : fastSearch 7 11 [3, 1, 6, 4, 2, 0, 7, 5] = out186 :=
  of_decide_eq_true checkedBatch185.2.1

theorem next187 : fastNext 7 [1, 3, 0, 2, 4, 6, 5, 7] = [[[1, 3], [0, 2], [4], [6], [5], [7]], [[1, 3], [0], [2, 4], [6], [5], [7]], [[1], [3], [0, 2, 4], [6], [5], [7]], [[1, 3], [0], [2], [4, 6], [5], [7]], [[1], [3], [0, 2], [4, 6], [5], [7]], [[1], [3], [0], [2, 4, 6], [5], [7]], [[1], [3], [0, 2, 4], [6], [5, 7]], [[1, 3], [0, 2], [4, 6], [5, 7]], [[1], [3], [0], [2, 4, 6], [5, 7]], [[1], [3], [0, 2, 4, 6], [5, 7]], [[1, 3], [0, 2, 4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch185.2.2.1

theorem checked188 : fastSearch 7 11 [1, 4, 3, 0, 2, 6, 5, 7] = out188 :=
  of_decide_eq_true checkedBatch185.2.2.2.1

theorem checked189 : fastSearch 7 10 [3, 1, 0, 6, 4, 2, 5, 7] = out189 :=
  of_decide_eq_true checkedBatch185.2.2.2.2

def out190 : List Schedule := []

def out191 : List Schedule := []

def out192 : List Schedule := []

def out193 : List Schedule := []

def out194 : List Schedule := []

private theorem checkedBatch190 :
    (decide (fastSearch 7 10 [1, 3, 6, 4, 0, 2, 5, 7] = out190) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 0, 4, 6, 5, 2, 7] = out191) = true) ∧
    (decide (fastSearch 7 10 [1, 3, 4, 0, 6, 5, 2, 7] = out192) = true) ∧
    (decide (fastSearch 7 10 [1, 3, 0, 6, 4, 5, 2, 7] = out193) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 6, 4, 0, 5, 2, 7] = out194) = true) := by decide +kernel

theorem checked190 : fastSearch 7 10 [1, 3, 6, 4, 0, 2, 5, 7] = out190 :=
  of_decide_eq_true checkedBatch190.1

theorem checked191 : fastSearch 7 10 [3, 1, 0, 4, 6, 5, 2, 7] = out191 :=
  of_decide_eq_true checkedBatch190.2.1

theorem checked192 : fastSearch 7 10 [1, 3, 4, 0, 6, 5, 2, 7] = out192 :=
  of_decide_eq_true checkedBatch190.2.2.1

theorem checked193 : fastSearch 7 10 [1, 3, 0, 6, 4, 5, 2, 7] = out193 :=
  of_decide_eq_true checkedBatch190.2.2.2.1

theorem checked194 : fastSearch 7 10 [3, 1, 6, 4, 0, 5, 2, 7] = out194 :=
  of_decide_eq_true checkedBatch190.2.2.2.2

def out195 : List Schedule := []

def out196 : List Schedule := []

def out197 : List Schedule := []

def out198 : List Schedule := []

def out199 : List Schedule := []

private theorem checkedBatch195 :
    (decide (fastSearch 7 10 [1, 3, 6, 4, 0, 2, 7, 5] = out195) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 4, 0, 6, 7, 5, 2] = out196) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 0, 6, 4, 7, 5, 2] = out197) = true) ∧
    (decide (fastSearch 7 10 [1, 3, 6, 4, 0, 7, 5, 2] = out198) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 6, 4, 0, 7, 5, 2] = out199) = true) := by decide +kernel

theorem checked195 : fastSearch 7 10 [1, 3, 6, 4, 0, 2, 7, 5] = out195 :=
  of_decide_eq_true checkedBatch195.1

theorem checked196 : fastSearch 7 10 [3, 1, 4, 0, 6, 7, 5, 2] = out196 :=
  of_decide_eq_true checkedBatch195.2.1

theorem checked197 : fastSearch 7 10 [3, 1, 0, 6, 4, 7, 5, 2] = out197 :=
  of_decide_eq_true checkedBatch195.2.2.1

theorem checked198 : fastSearch 7 10 [1, 3, 6, 4, 0, 7, 5, 2] = out198 :=
  of_decide_eq_true checkedBatch195.2.2.2.1

theorem checked199 : fastSearch 7 10 [3, 1, 6, 4, 0, 7, 5, 2] = out199 :=
  of_decide_eq_true checkedBatch195.2.2.2.2

end MarkedDeterminantCoverage7
