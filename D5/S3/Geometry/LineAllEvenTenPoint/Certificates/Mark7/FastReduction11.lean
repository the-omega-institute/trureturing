/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction11
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction11.checked220
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out220 : List Schedule := []

def out221 : List Schedule := []

def out222 : List Schedule := []

def out223 : List Schedule := []

def out224 : List Schedule := []

private theorem checkedBatch220 :
    (decide (fastSearch 7 11 [3, 4, 2, 0, 1, 5, 6, 7] = out220) = true) ∧
    (decide (fastSearch 7 11 [3, 2, 0, 4, 5, 1, 6, 7] = out221) = true) ∧
    (decide (fastSearch 7 10 [3, 4, 0, 5, 2, 1, 6, 7] = out222) = true) ∧
    (decide (fastSearch 7 10 [3, 4, 0, 2, 5, 6, 1, 7] = out223) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 4, 5, 2, 6, 1, 7] = out224) = true) := by decide +kernel

theorem checked220 : fastSearch 7 11 [3, 4, 2, 0, 1, 5, 6, 7] = out220 :=
  of_decide_eq_true checkedBatch220.1

theorem checked221 : fastSearch 7 11 [3, 2, 0, 4, 5, 1, 6, 7] = out221 :=
  of_decide_eq_true checkedBatch220.2.1

theorem checked222 : fastSearch 7 10 [3, 4, 0, 5, 2, 1, 6, 7] = out222 :=
  of_decide_eq_true checkedBatch220.2.2.1

theorem checked223 : fastSearch 7 10 [3, 4, 0, 2, 5, 6, 1, 7] = out223 :=
  of_decide_eq_true checkedBatch220.2.2.2.1

theorem checked224 : fastSearch 7 10 [3, 0, 4, 5, 2, 6, 1, 7] = out224 :=
  of_decide_eq_true checkedBatch220.2.2.2.2

def out225 : List Schedule := []

def out227 : List Schedule := []

def out228 : List Schedule := []

def out229 : List Schedule := []

private theorem checkedBatch225 :
    (decide (fastSearch 7 10 [3, 4, 0, 5, 2, 7, 6, 1] = out225) = true) ∧
    (decide (fastNext 7 [3, 0, 4, 2, 5, 1, 6, 7] = [[[3], [0, 4], [2, 5], [1], [6], [7]],
      [[3], [0, 4], [2], [5], [1, 6], [7]],
      [[3], [0], [4], [2, 5], [1, 6], [7]],
      [[3], [0, 4], [2, 5], [1, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [3, 2, 0, 4, 1, 6, 5, 7] = out227) = true) ∧
    (decide (fastSearch 7 11 [3, 0, 4, 2, 1, 6, 5, 7] = out228) = true) ∧
    (decide (fastSearch 7 11 [3, 0, 2, 4, 6, 5, 1, 7] = out229) = true) := by decide +kernel

theorem checked225 : fastSearch 7 10 [3, 4, 0, 5, 2, 7, 6, 1] = out225 :=
  of_decide_eq_true checkedBatch225.1

theorem next226 : fastNext 7 [3, 0, 4, 2, 5, 1, 6, 7] = [[[3], [0, 4], [2, 5], [1], [6], [7]], [[3], [0, 4], [2], [5], [1, 6], [7]], [[3], [0], [4], [2, 5], [1, 6], [7]], [[3], [0, 4], [2, 5], [1, 6, 7]]] :=
  of_decide_eq_true checkedBatch225.2.1

theorem checked227 : fastSearch 7 11 [3, 2, 0, 4, 1, 6, 5, 7] = out227 :=
  of_decide_eq_true checkedBatch225.2.2.1

theorem checked228 : fastSearch 7 11 [3, 0, 4, 2, 1, 6, 5, 7] = out228 :=
  of_decide_eq_true checkedBatch225.2.2.2.1

theorem checked229 : fastSearch 7 11 [3, 0, 2, 4, 6, 5, 1, 7] = out229 :=
  of_decide_eq_true checkedBatch225.2.2.2.2

def out230 : List Schedule := []

def out231 : List Schedule := []

def out232 : List Schedule := []

def out233 : List Schedule := []

def out234 : List Schedule := []

private theorem checkedBatch230 :
    (decide (fastSearch 7 11 [3, 4, 2, 0, 6, 5, 1, 7] = out230) = true) ∧
    (decide (fastSearch 7 11 [3, 4, 2, 0, 1, 5, 7, 6] = out231) = true) ∧
    (decide (fastSearch 7 11 [3, 4, 2, 0, 1, 7, 6, 5] = out232) = true) ∧
    (decide (fastSearch 7 11 [3, 2, 0, 4, 7, 6, 5, 1] = out233) = true) ∧
    (decide (fastSearch 7 11 [3, 0, 4, 2, 7, 6, 5, 1] = out234) = true) := by decide +kernel

theorem checked230 : fastSearch 7 11 [3, 4, 2, 0, 6, 5, 1, 7] = out230 :=
  of_decide_eq_true checkedBatch230.1

theorem checked231 : fastSearch 7 11 [3, 4, 2, 0, 1, 5, 7, 6] = out231 :=
  of_decide_eq_true checkedBatch230.2.1

theorem checked232 : fastSearch 7 11 [3, 4, 2, 0, 1, 7, 6, 5] = out232 :=
  of_decide_eq_true checkedBatch230.2.2.1

theorem checked233 : fastSearch 7 11 [3, 2, 0, 4, 7, 6, 5, 1] = out233 :=
  of_decide_eq_true checkedBatch230.2.2.2.1

theorem checked234 : fastSearch 7 11 [3, 0, 4, 2, 7, 6, 5, 1] = out234 :=
  of_decide_eq_true checkedBatch230.2.2.2.2

def out235 : List Schedule := []

def out237 : List Schedule := []

def out238 : List Schedule := []

def out239 : List Schedule := []

private theorem checkedBatch235 :
    (decide (fastSearch 7 11 [3, 4, 2, 0, 7, 6, 5, 1] = out235) = true) ∧
    (decide (fastNext 7 [3, 0, 2, 4, 1, 5, 6, 7] = [[[3], [0, 2, 4], [1], [5], [6], [7]],
      [[3], [0, 2], [4], [1, 5], [6], [7]],
      [[3], [0], [2, 4], [1, 5], [6], [7]],
      [[3], [0, 2], [4], [1], [5, 6], [7]],
      [[3], [0], [2, 4], [1], [5, 6], [7]],
      [[3], [0], [2], [4], [1, 5, 6], [7]],
      [[3], [0, 2, 4], [1, 5, 6], [7]],
      [[3], [0, 2, 4], [1], [5], [6, 7]],
      [[3], [0, 2, 4], [1], [5, 6, 7]],
      [[3], [0, 2], [4], [1, 5, 6, 7]],
      [[3], [0], [2, 4], [1, 5, 6, 7]],
      [[3], [0, 2, 4], [1, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [3, 2, 0, 5, 1, 4, 6, 7] = out237) = true) ∧
    (decide (fastSearch 7 11 [3, 2, 0, 1, 5, 6, 4, 7] = out238) = true) ∧
    (decide (fastSearch 7 11 [3, 0, 2, 5, 1, 6, 4, 7] = out239) = true) := by decide +kernel

theorem checked235 : fastSearch 7 11 [3, 4, 2, 0, 7, 6, 5, 1] = out235 :=
  of_decide_eq_true checkedBatch235.1

theorem next236 : fastNext 7 [3, 0, 2, 4, 1, 5, 6, 7] = [[[3], [0, 2, 4], [1], [5], [6], [7]], [[3], [0, 2], [4], [1, 5], [6], [7]], [[3], [0], [2, 4], [1, 5], [6], [7]], [[3], [0, 2], [4], [1], [5, 6], [7]], [[3], [0], [2, 4], [1], [5, 6], [7]], [[3], [0], [2], [4], [1, 5, 6], [7]], [[3], [0, 2, 4], [1, 5, 6], [7]], [[3], [0, 2, 4], [1], [5], [6, 7]], [[3], [0, 2, 4], [1], [5, 6, 7]], [[3], [0, 2], [4], [1, 5, 6, 7]], [[3], [0], [2, 4], [1, 5, 6, 7]], [[3], [0, 2, 4], [1, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch235.2.1

theorem checked237 : fastSearch 7 11 [3, 2, 0, 5, 1, 4, 6, 7] = out237 :=
  of_decide_eq_true checkedBatch235.2.2.1

theorem checked238 : fastSearch 7 11 [3, 2, 0, 1, 5, 6, 4, 7] = out238 :=
  of_decide_eq_true checkedBatch235.2.2.2.1

theorem checked239 : fastSearch 7 11 [3, 0, 2, 5, 1, 6, 4, 7] = out239 :=
  of_decide_eq_true checkedBatch235.2.2.2.2

end MarkedDeterminantCoverage7
