/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction9
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction9.next180
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out181 : List Schedule := []

def out183 : List Schedule := []

def out184 : List Schedule := []

private theorem checkedBatch180 :
    (decide (fastNext 5 [1, 0, 4, 2, 7, 5, 3, 6] = [[[1], [0, 4], [2, 7], [5], [3], [6]],
      [[1], [0, 4], [2], [7], [5], [3, 6]],
      [[1], [0], [4], [2, 7], [5], [3, 6]]]) = true) ∧
    (decide (fastSearch 5 11 [1, 4, 0, 7, 5, 3, 2, 6] = out181) = true) ∧
    (decide (fastNext 5 [1, 0, 4, 2, 3, 5, 7, 6] = [[[1], [0, 4], [2, 3], [5], [7], [6]],
      [[1], [0], [4], [2], [3, 5, 7], [6]],
      [[1], [0, 4], [2, 3, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 5 12 [1, 4, 2, 0, 3, 7, 6, 5] = out183) = true) ∧
    (decide (fastSearch 5 12 [1, 2, 0, 4, 7, 6, 5, 3] = out184) = true) := by decide +kernel

theorem next180 : fastNext 5 [1, 0, 4, 2, 7, 5, 3, 6] = [[[1], [0, 4], [2, 7], [5], [3], [6]], [[1], [0, 4], [2], [7], [5], [3, 6]], [[1], [0], [4], [2, 7], [5], [3, 6]]] :=
  of_decide_eq_true checkedBatch180.1

theorem checked181 : fastSearch 5 11 [1, 4, 0, 7, 5, 3, 2, 6] = out181 :=
  of_decide_eq_true checkedBatch180.2.1

theorem next182 : fastNext 5 [1, 0, 4, 2, 3, 5, 7, 6] = [[[1], [0, 4], [2, 3], [5], [7], [6]], [[1], [0], [4], [2], [3, 5, 7], [6]], [[1], [0, 4], [2, 3, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch180.2.2.1

theorem checked183 : fastSearch 5 12 [1, 4, 2, 0, 3, 7, 6, 5] = out183 :=
  of_decide_eq_true checkedBatch180.2.2.2.1

theorem checked184 : fastSearch 5 12 [1, 2, 0, 4, 7, 6, 5, 3] = out184 :=
  of_decide_eq_true checkedBatch180.2.2.2.2

def out185 : List Schedule := []

def out186 : List Schedule := []

def out188 : List Schedule := []

def out189 : List Schedule := []

private theorem checkedBatch185 :
    (decide (fastSearch 5 12 [1, 0, 4, 2, 7, 6, 5, 3] = out185) = true) ∧
    (decide (fastSearch 5 12 [1, 4, 2, 0, 7, 6, 5, 3] = out186) = true) ∧
    (decide (fastNext 5 [1, 0, 2, 4, 3, 5, 6, 7] = [[[1], [0, 2, 4], [3], [5], [6], [7]],
      [[1], [0, 2, 4], [3, 5], [6], [7]],
      [[1], [0, 2, 4], [3], [5, 6], [7]],
      [[1], [0], [2], [4], [3, 5, 6], [7]],
      [[1], [0, 2, 4], [3, 5, 6], [7]],
      [[1], [0, 2], [4], [3], [5], [6, 7]],
      [[1], [0], [2, 4], [3], [5], [6, 7]],
      [[1], [0, 2, 4], [3], [5, 6, 7]],
      [[1], [0, 2], [4], [3, 5, 6, 7]],
      [[1], [0], [2, 4], [3, 5, 6, 7]],
      [[1], [0, 2, 4], [3, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 5 10 [4, 2, 3, 0, 1, 5, 6, 7] = out188) = true) ∧
    (decide (fastSearch 5 10 [2, 4, 0, 3, 6, 5, 1, 7] = out189) = true) := by decide +kernel

theorem checked185 : fastSearch 5 12 [1, 0, 4, 2, 7, 6, 5, 3] = out185 :=
  of_decide_eq_true checkedBatch185.1

theorem checked186 : fastSearch 5 12 [1, 4, 2, 0, 7, 6, 5, 3] = out186 :=
  of_decide_eq_true checkedBatch185.2.1

theorem next187 : fastNext 5 [1, 0, 2, 4, 3, 5, 6, 7] = [[[1], [0, 2, 4], [3], [5], [6], [7]], [[1], [0, 2, 4], [3, 5], [6], [7]], [[1], [0, 2, 4], [3], [5, 6], [7]], [[1], [0], [2], [4], [3, 5, 6], [7]], [[1], [0, 2, 4], [3, 5, 6], [7]], [[1], [0, 2], [4], [3], [5], [6, 7]], [[1], [0], [2, 4], [3], [5], [6, 7]], [[1], [0, 2, 4], [3], [5, 6, 7]], [[1], [0, 2], [4], [3, 5, 6, 7]], [[1], [0], [2, 4], [3, 5, 6, 7]], [[1], [0, 2, 4], [3, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch185.2.2.1

theorem checked188 : fastSearch 5 10 [4, 2, 3, 0, 1, 5, 6, 7] = out188 :=
  of_decide_eq_true checkedBatch185.2.2.2.1

theorem checked189 : fastSearch 5 10 [2, 4, 0, 3, 6, 5, 1, 7] = out189 :=
  of_decide_eq_true checkedBatch185.2.2.2.2

def out190 : List Schedule := []

def out191 : List Schedule := []

def out192 : List Schedule := []

def out193 : List Schedule := []

def out194 : List Schedule := []

private theorem checkedBatch190 :
    (decide (fastSearch 5 10 [4, 2, 3, 0, 6, 5, 1, 7] = out190) = true) ∧
    (decide (fastSearch 5 10 [4, 2, 0, 3, 1, 5, 7, 6] = out191) = true) ∧
    (decide (fastSearch 5 10 [2, 4, 3, 0, 1, 5, 7, 6] = out192) = true) ∧
    (decide (fastSearch 5 10 [4, 2, 3, 0, 5, 1, 7, 6] = out193) = true) ∧
    (decide (fastSearch 5 10 [4, 2, 3, 0, 1, 7, 6, 5] = out194) = true) := by decide +kernel

theorem checked190 : fastSearch 5 10 [4, 2, 3, 0, 6, 5, 1, 7] = out190 :=
  of_decide_eq_true checkedBatch190.1

theorem checked191 : fastSearch 5 10 [4, 2, 0, 3, 1, 5, 7, 6] = out191 :=
  of_decide_eq_true checkedBatch190.2.1

theorem checked192 : fastSearch 5 10 [2, 4, 3, 0, 1, 5, 7, 6] = out192 :=
  of_decide_eq_true checkedBatch190.2.2.1

theorem checked193 : fastSearch 5 10 [4, 2, 3, 0, 5, 1, 7, 6] = out193 :=
  of_decide_eq_true checkedBatch190.2.2.2.1

theorem checked194 : fastSearch 5 10 [4, 2, 3, 0, 1, 7, 6, 5] = out194 :=
  of_decide_eq_true checkedBatch190.2.2.2.2

def out195 : List Schedule := []

def out196 : List Schedule := []

def out197 : List Schedule := []

def out199 : List Schedule := []

private theorem checkedBatch195 :
    (decide (fastSearch 5 10 [4, 2, 0, 3, 7, 6, 5, 1] = out195) = true) ∧
    (decide (fastSearch 5 10 [2, 4, 3, 0, 7, 6, 5, 1] = out196) = true) ∧
    (decide (fastSearch 5 10 [4, 2, 3, 0, 7, 6, 5, 1] = out197) = true) ∧
    (decide (fastNext 5 [2, 4, 0, 3, 1, 5, 6, 7] = [[[2, 4], [0, 3], [1], [5], [6], [7]],
      [[2], [4], [0], [3], [1, 5, 6], [7]],
      [[2, 4], [0, 3], [1, 5, 6], [7]],
      [[2, 4], [0], [3], [1], [5], [6, 7]],
      [[2], [4], [0, 3], [1], [5], [6, 7]],
      [[2, 4], [0, 3], [1, 5], [6, 7]],
      [[2, 4], [0, 3], [1], [5, 6, 7]],
      [[2, 4], [0], [3], [1, 5, 6, 7]],
      [[2], [4], [0, 3], [1, 5, 6, 7]],
      [[2, 4], [0, 3], [1, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 5 10 [2, 4, 0, 6, 1, 5, 3, 7] = out199) = true) := by decide +kernel

theorem checked195 : fastSearch 5 10 [4, 2, 0, 3, 7, 6, 5, 1] = out195 :=
  of_decide_eq_true checkedBatch195.1

theorem checked196 : fastSearch 5 10 [2, 4, 3, 0, 7, 6, 5, 1] = out196 :=
  of_decide_eq_true checkedBatch195.2.1

theorem checked197 : fastSearch 5 10 [4, 2, 3, 0, 7, 6, 5, 1] = out197 :=
  of_decide_eq_true checkedBatch195.2.2.1

theorem next198 : fastNext 5 [2, 4, 0, 3, 1, 5, 6, 7] = [[[2, 4], [0, 3], [1], [5], [6], [7]], [[2], [4], [0], [3], [1, 5, 6], [7]], [[2, 4], [0, 3], [1, 5, 6], [7]], [[2, 4], [0], [3], [1], [5], [6, 7]], [[2], [4], [0, 3], [1], [5], [6, 7]], [[2, 4], [0, 3], [1, 5], [6, 7]], [[2, 4], [0, 3], [1], [5, 6, 7]], [[2, 4], [0], [3], [1, 5, 6, 7]], [[2], [4], [0, 3], [1, 5, 6, 7]], [[2, 4], [0, 3], [1, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch195.2.2.2.1

theorem checked199 : fastSearch 5 10 [2, 4, 0, 6, 1, 5, 3, 7] = out199 :=
  of_decide_eq_true checkedBatch195.2.2.2.2

end MarkedDeterminantCoverage5
