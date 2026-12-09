/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction11
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction11.checked220
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out220 : List Schedule := []

def out221 : List Schedule := []

def out223 : List Schedule := []

def out224 : List Schedule := []

private theorem checkedBatch220 :
    (decide (fastSearch 5 11 [2, 4, 0, 1, 6, 5, 7, 3] = out220) = true) ∧
    (decide (fastSearch 5 11 [2, 0, 4, 6, 1, 5, 7, 3] = out221) = true) ∧
    (decide (fastNext 5 [2, 0, 4, 1, 6, 5, 3, 7] = [[[2], [0, 4], [1, 6], [5], [3], [7]],
      [[2], [0, 4], [1], [6], [5], [3, 7]],
      [[2], [0], [4], [1, 6], [5], [3, 7]]]) = true) ∧
    (decide (fastSearch 5 11 [2, 4, 1, 0, 3, 5, 7, 6] = out223) = true) ∧
    (decide (fastSearch 5 11 [2, 4, 1, 0, 5, 3, 7, 6] = out224) = true) := by decide +kernel

theorem checked220 : fastSearch 5 11 [2, 4, 0, 1, 6, 5, 7, 3] = out220 :=
  of_decide_eq_true checkedBatch220.1

theorem checked221 : fastSearch 5 11 [2, 0, 4, 6, 1, 5, 7, 3] = out221 :=
  of_decide_eq_true checkedBatch220.2.1

theorem next222 : fastNext 5 [2, 0, 4, 1, 6, 5, 3, 7] = [[[2], [0, 4], [1, 6], [5], [3], [7]], [[2], [0, 4], [1], [6], [5], [3, 7]], [[2], [0], [4], [1, 6], [5], [3, 7]]] :=
  of_decide_eq_true checkedBatch220.2.2.1

theorem checked223 : fastSearch 5 11 [2, 4, 1, 0, 3, 5, 7, 6] = out223 :=
  of_decide_eq_true checkedBatch220.2.2.2.1

theorem checked224 : fastSearch 5 11 [2, 4, 1, 0, 5, 3, 7, 6] = out224 :=
  of_decide_eq_true checkedBatch220.2.2.2.2

def out225 : List Schedule := []

def out226 : List Schedule := []

def out227 : List Schedule := []

def out229 : List Schedule := []

private theorem checkedBatch225 :
    (decide (fastSearch 5 11 [2, 4, 1, 0, 3, 7, 5, 6] = out225) = true) ∧
    (decide (fastSearch 5 11 [2, 0, 1, 4, 7, 5, 3, 6] = out226) = true) ∧
    (decide (fastSearch 5 11 [2, 4, 1, 0, 7, 5, 3, 6] = out227) = true) ∧
    (decide (fastNext 5 [2, 0, 1, 4, 3, 5, 7, 6] = [[[2], [0, 1, 4], [3], [5], [7], [6]],
      [[2], [0, 1, 4], [3, 5], [7], [6]],
      [[2], [0, 1, 4], [3], [5, 7], [6]],
      [[2], [0], [1], [4], [3, 5, 7], [6]],
      [[2], [0, 1, 4], [3, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 5 11 [4, 2, 0, 1, 3, 5, 7, 6] = out229) = true) := by decide +kernel

theorem checked225 : fastSearch 5 11 [2, 4, 1, 0, 3, 7, 5, 6] = out225 :=
  of_decide_eq_true checkedBatch225.1

theorem checked226 : fastSearch 5 11 [2, 0, 1, 4, 7, 5, 3, 6] = out226 :=
  of_decide_eq_true checkedBatch225.2.1

theorem checked227 : fastSearch 5 11 [2, 4, 1, 0, 7, 5, 3, 6] = out227 :=
  of_decide_eq_true checkedBatch225.2.2.1

theorem next228 : fastNext 5 [2, 0, 1, 4, 3, 5, 7, 6] = [[[2], [0, 1, 4], [3], [5], [7], [6]], [[2], [0, 1, 4], [3, 5], [7], [6]], [[2], [0, 1, 4], [3], [5, 7], [6]], [[2], [0], [1], [4], [3, 5, 7], [6]], [[2], [0, 1, 4], [3, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch225.2.2.2.1

theorem checked229 : fastSearch 5 11 [4, 2, 0, 1, 3, 5, 7, 6] = out229 :=
  of_decide_eq_true checkedBatch225.2.2.2.2

def out230 : List Schedule := []

def out231 : List Schedule := []

def out232 : List Schedule := []

def out233 : List Schedule := []

def out234 : List Schedule := []

private theorem checkedBatch230 :
    (decide (fastSearch 5 11 [0, 4, 2, 3, 1, 5, 7, 6] = out230) = true) ∧
    (decide (fastSearch 5 11 [4, 2, 0, 1, 5, 3, 7, 6] = out231) = true) ∧
    (decide (fastSearch 5 11 [4, 2, 0, 5, 3, 1, 7, 6] = out232) = true) ∧
    (decide (fastSearch 5 11 [4, 2, 0, 1, 3, 7, 5, 6] = out233) = true) ∧
    (decide (fastSearch 5 10 [4, 2, 0, 1, 7, 5, 3, 6] = out234) = true) := by decide +kernel

theorem checked230 : fastSearch 5 11 [0, 4, 2, 3, 1, 5, 7, 6] = out230 :=
  of_decide_eq_true checkedBatch230.1

theorem checked231 : fastSearch 5 11 [4, 2, 0, 1, 5, 3, 7, 6] = out231 :=
  of_decide_eq_true checkedBatch230.2.1

theorem checked232 : fastSearch 5 11 [4, 2, 0, 5, 3, 1, 7, 6] = out232 :=
  of_decide_eq_true checkedBatch230.2.2.1

theorem checked233 : fastSearch 5 11 [4, 2, 0, 1, 3, 7, 5, 6] = out233 :=
  of_decide_eq_true checkedBatch230.2.2.2.1

theorem checked234 : fastSearch 5 10 [4, 2, 0, 1, 7, 5, 3, 6] = out234 :=
  of_decide_eq_true checkedBatch230.2.2.2.2

def out235 : List Schedule := [[[[2], [0, 4, 7], [1, 5], [3], [6]], [[2], [7], [4], [0, 5], [1, 3, 6]], [[2, 7], [4], [5], [0, 6], [3], [1]], [[7], [2, 4, 5, 6], [0, 3], [1]], [[7], [6], [5], [4], [2, 3], [0, 1]]]]

def out236 : List Schedule := []

def out237 : List Schedule := []

def out238 : List Schedule := []

def out239 : List Schedule := []

private theorem checkedBatch235 :
    (decide (fastSearch 5 10 [2, 0, 4, 7, 1, 5, 3, 6] = out235) = true) ∧
    (decide (fastSearch 5 10 [0, 4, 2, 7, 1, 5, 3, 6] = out236) = true) ∧
    (decide (fastSearch 5 10 [2, 0, 4, 1, 7, 5, 6, 3] = out237) = true) ∧
    (decide (fastSearch 5 10 [0, 4, 2, 1, 7, 5, 6, 3] = out238) = true) ∧
    (decide (fastSearch 5 10 [0, 2, 4, 7, 1, 5, 6, 3] = out239) = true) := by decide +kernel

theorem checked235 : fastSearch 5 10 [2, 0, 4, 7, 1, 5, 3, 6] = out235 :=
  of_decide_eq_true checkedBatch235.1

theorem checked236 : fastSearch 5 10 [0, 4, 2, 7, 1, 5, 3, 6] = out236 :=
  of_decide_eq_true checkedBatch235.2.1

theorem checked237 : fastSearch 5 10 [2, 0, 4, 1, 7, 5, 6, 3] = out237 :=
  of_decide_eq_true checkedBatch235.2.2.1

theorem checked238 : fastSearch 5 10 [0, 4, 2, 1, 7, 5, 6, 3] = out238 :=
  of_decide_eq_true checkedBatch235.2.2.2.1

theorem checked239 : fastSearch 5 10 [0, 2, 4, 7, 1, 5, 6, 3] = out239 :=
  of_decide_eq_true checkedBatch235.2.2.2.2

end MarkedDeterminantCoverage5
