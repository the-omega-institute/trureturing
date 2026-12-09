/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction11
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction11.checked220
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out220 : List Schedule := []

def out221 : List Schedule := []

def out222 : List Schedule := []

def out224 : List Schedule := []

private theorem checkedBatch220 :
    (decide (fastSearch 2 9 [1, 6, 2, 3, 0, 7, 5, 4] = out220) = true) ∧
    (decide (fastSearch 2 9 [1, 6, 2, 0, 7, 3, 5, 4] = out221) = true) ∧
    (decide (fastSearch 2 9 [6, 1, 2, 7, 3, 0, 5, 4] = out222) = true) ∧
    (decide (fastNext 2 [1, 6, 2, 0, 3, 7, 4, 5] = [[[1, 6], [2], [0, 3], [7], [4], [5]],
      [[1, 6], [2], [0], [3, 7], [4], [5]],
      [[1], [6], [2], [0, 3, 7], [4], [5]],
      [[1, 6], [2], [0], [3], [7], [4, 5]],
      [[1], [6], [2], [0, 3], [7], [4, 5]],
      [[1], [6], [2], [0], [3, 7], [4, 5]],
      [[1, 6], [2], [0, 3, 7], [4, 5]]]) = true) ∧
    (decide (fastSearch 2 10 [1, 0, 2, 6, 7, 3, 5, 4] = out224) = true) := by decide +kernel

theorem checked220 : fastSearch 2 9 [1, 6, 2, 3, 0, 7, 5, 4] = out220 :=
  of_decide_eq_true checkedBatch220.1

theorem checked221 : fastSearch 2 9 [1, 6, 2, 0, 7, 3, 5, 4] = out221 :=
  of_decide_eq_true checkedBatch220.2.1

theorem checked222 : fastSearch 2 9 [6, 1, 2, 7, 3, 0, 5, 4] = out222 :=
  of_decide_eq_true checkedBatch220.2.2.1

theorem next223 : fastNext 2 [1, 6, 2, 0, 3, 7, 4, 5] = [[[1, 6], [2], [0, 3], [7], [4], [5]], [[1, 6], [2], [0], [3, 7], [4], [5]], [[1], [6], [2], [0, 3, 7], [4], [5]], [[1, 6], [2], [0], [3], [7], [4, 5]], [[1], [6], [2], [0, 3], [7], [4, 5]], [[1], [6], [2], [0], [3, 7], [4, 5]], [[1, 6], [2], [0, 3, 7], [4, 5]]] :=
  of_decide_eq_true checkedBatch220.2.2.2.1

theorem checked224 : fastSearch 2 10 [1, 0, 2, 6, 7, 3, 5, 4] = out224 :=
  of_decide_eq_true checkedBatch220.2.2.2.2

def out225 : List Schedule := []

def out227 : List Schedule := []

def out229 : List Schedule := []

private theorem checkedBatch225 :
    (decide (fastSearch 2 10 [1, 6, 2, 0, 7, 3, 5, 4] = out225) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 6, 3, 7, 4, 5] = [[[1], [0, 2, 6], [3], [7], [4], [5]],
      [[1], [0], [2], [6], [3, 7], [4, 5]],
      [[1], [0, 2, 6], [3, 7], [4, 5]]]) = true) ∧
    (decide (fastSearch 2 11 [1, 6, 3, 2, 0, 7, 4, 5] = out227) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 3, 6, 4, 7, 5] = [[[1], [0, 2, 3], [6], [4], [7], [5]],
      [[1], [0], [2], [3, 6], [4, 7], [5]],
      [[1], [0, 2, 3, 6], [4, 7], [5]]]) = true) ∧
    (decide (fastSearch 2 12 [1, 3, 2, 0, 6, 4, 7, 5] = out229) = true) := by decide +kernel

theorem checked225 : fastSearch 2 10 [1, 6, 2, 0, 7, 3, 5, 4] = out225 :=
  of_decide_eq_true checkedBatch225.1

theorem next226 : fastNext 2 [1, 0, 2, 6, 3, 7, 4, 5] = [[[1], [0, 2, 6], [3], [7], [4], [5]], [[1], [0], [2], [6], [3, 7], [4, 5]], [[1], [0, 2, 6], [3, 7], [4, 5]]] :=
  of_decide_eq_true checkedBatch225.2.1

theorem checked227 : fastSearch 2 11 [1, 6, 3, 2, 0, 7, 4, 5] = out227 :=
  of_decide_eq_true checkedBatch225.2.2.1

theorem next228 : fastNext 2 [1, 0, 2, 3, 6, 4, 7, 5] = [[[1], [0, 2, 3], [6], [4], [7], [5]], [[1], [0], [2], [3, 6], [4, 7], [5]], [[1], [0, 2, 3, 6], [4, 7], [5]]] :=
  of_decide_eq_true checkedBatch225.2.2.2.1

theorem checked229 : fastSearch 2 12 [1, 3, 2, 0, 6, 4, 7, 5] = out229 :=
  of_decide_eq_true checkedBatch225.2.2.2.2

def out230 : List Schedule := []

def out231 : List Schedule := []

def out233 : List Schedule := []

def out234 : List Schedule := []

private theorem checkedBatch230 :
    (decide (fastSearch 2 12 [1, 0, 6, 4, 3, 2, 7, 5] = out230) = true) ∧
    (decide (fastSearch 2 12 [1, 6, 4, 3, 2, 0, 7, 5] = out231) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 3, 4, 6, 5, 7] = [[[1], [0, 2, 3], [4], [6], [5], [7]],
      [[1], [0], [2], [3, 4, 6], [5], [7]],
      [[1], [0, 2], [3, 4, 6], [5], [7]],
      [[1], [0, 2, 3, 4, 6], [5], [7]],
      [[1], [0], [2], [3, 4], [6], [5, 7]],
      [[1], [0, 2, 3, 4], [6], [5, 7]],
      [[1], [0], [2], [3], [4, 6], [5, 7]],
      [[1], [0, 2, 3], [4, 6], [5, 7]],
      [[1], [0], [2, 3, 4, 6], [5, 7]],
      [[1], [0, 2, 3, 4, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 2 13 [3, 2, 1, 0, 4, 6, 5, 7] = out233) = true) ∧
    (decide (fastSearch 2 11 [4, 0, 2, 3, 1, 6, 5, 7] = out234) = true) := by decide +kernel

theorem checked230 : fastSearch 2 12 [1, 0, 6, 4, 3, 2, 7, 5] = out230 :=
  of_decide_eq_true checkedBatch230.1

theorem checked231 : fastSearch 2 12 [1, 6, 4, 3, 2, 0, 7, 5] = out231 :=
  of_decide_eq_true checkedBatch230.2.1

theorem next232 : fastNext 2 [1, 0, 2, 3, 4, 6, 5, 7] = [[[1], [0, 2, 3], [4], [6], [5], [7]], [[1], [0], [2], [3, 4, 6], [5], [7]], [[1], [0, 2], [3, 4, 6], [5], [7]], [[1], [0, 2, 3, 4, 6], [5], [7]], [[1], [0], [2], [3, 4], [6], [5, 7]], [[1], [0, 2, 3, 4], [6], [5, 7]], [[1], [0], [2], [3], [4, 6], [5, 7]], [[1], [0, 2, 3], [4, 6], [5, 7]], [[1], [0], [2, 3, 4, 6], [5, 7]], [[1], [0, 2, 3, 4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch230.2.2.1

theorem checked233 : fastSearch 2 13 [3, 2, 1, 0, 4, 6, 5, 7] = out233 :=
  of_decide_eq_true checkedBatch230.2.2.2.1

theorem checked234 : fastSearch 2 11 [4, 0, 2, 3, 1, 6, 5, 7] = out234 :=
  of_decide_eq_true checkedBatch230.2.2.2.2

def out235 : List Schedule := []

def out236 : List Schedule := []

def out237 : List Schedule := []

def out238 : List Schedule := []

def out239 : List Schedule := []

private theorem checkedBatch235 :
    (decide (fastSearch 2 11 [4, 0, 2, 1, 6, 3, 5, 7] = out235) = true) ∧
    (decide (fastSearch 2 11 [0, 4, 2, 6, 3, 1, 5, 7] = out236) = true) ∧
    (decide (fastSearch 2 11 [4, 0, 2, 1, 3, 6, 7, 5] = out237) = true) ∧
    (decide (fastSearch 2 11 [0, 4, 2, 3, 1, 6, 7, 5] = out238) = true) ∧
    (decide (fastSearch 2 10 [4, 0, 2, 6, 1, 3, 7, 5] = out239) = true) := by decide +kernel

theorem checked235 : fastSearch 2 11 [4, 0, 2, 1, 6, 3, 5, 7] = out235 :=
  of_decide_eq_true checkedBatch235.1

theorem checked236 : fastSearch 2 11 [0, 4, 2, 6, 3, 1, 5, 7] = out236 :=
  of_decide_eq_true checkedBatch235.2.1

theorem checked237 : fastSearch 2 11 [4, 0, 2, 1, 3, 6, 7, 5] = out237 :=
  of_decide_eq_true checkedBatch235.2.2.1

theorem checked238 : fastSearch 2 11 [0, 4, 2, 3, 1, 6, 7, 5] = out238 :=
  of_decide_eq_true checkedBatch235.2.2.2.1

theorem checked239 : fastSearch 2 10 [4, 0, 2, 6, 1, 3, 7, 5] = out239 :=
  of_decide_eq_true checkedBatch235.2.2.2.2

end MarkedDeterminantCoverage2
