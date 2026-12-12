/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction12
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction12.checked240
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out240 : List Schedule := []

def out241 : List Schedule := []

def out243 : List Schedule := []

private theorem checkedBatch240 :
    (decide (fastSearch 2 10 [4, 0, 2, 1, 6, 7, 3, 5] = out240) = true) ∧
    (decide (fastSearch 2 10 [0, 4, 2, 6, 1, 7, 3, 5] = out241) = true) ∧
    (decide (fastNext 2 [0, 4, 2, 1, 6, 3, 7, 5] = [[[0, 4], [2], [1, 6], [3], [7], [5]],
      [[0, 4], [2], [1], [6], [3, 7], [5]],
      [[0], [4], [2], [1, 6], [3, 7], [5]]]) = true) ∧
    (decide (fastSearch 2 11 [4, 0, 2, 6, 3, 1, 7, 5] = out243) = true) ∧
    (decide (fastNext 2 [0, 4, 2, 1, 3, 6, 5, 7] = [[[0, 4], [2], [1, 3], [6], [5], [7]],
      [[0, 4], [2], [1], [3, 6], [5], [7]],
      [[0], [4], [2], [1, 3, 6], [5], [7]],
      [[0, 4], [2], [1], [3], [6], [5, 7]],
      [[0], [4], [2], [1, 3], [6], [5, 7]],
      [[0], [4], [2], [1], [3, 6], [5, 7]],
      [[0, 4], [2], [1, 3, 6], [5, 7]]]) = true) := by decide +kernel

theorem checked240 : fastSearch 2 10 [4, 0, 2, 1, 6, 7, 3, 5] = out240 :=
  of_decide_eq_true checkedBatch240.1

theorem checked241 : fastSearch 2 10 [0, 4, 2, 6, 1, 7, 3, 5] = out241 :=
  of_decide_eq_true checkedBatch240.2.1

theorem next242 : fastNext 2 [0, 4, 2, 1, 6, 3, 7, 5] = [[[0, 4], [2], [1, 6], [3], [7], [5]], [[0, 4], [2], [1], [6], [3, 7], [5]], [[0], [4], [2], [1, 6], [3, 7], [5]]] :=
  of_decide_eq_true checkedBatch240.2.2.1

theorem checked243 : fastSearch 2 11 [4, 0, 2, 6, 3, 1, 7, 5] = out243 :=
  of_decide_eq_true checkedBatch240.2.2.2.1

theorem next244 : fastNext 2 [0, 4, 2, 1, 3, 6, 5, 7] = [[[0, 4], [2], [1, 3], [6], [5], [7]], [[0, 4], [2], [1], [3, 6], [5], [7]], [[0], [4], [2], [1, 3, 6], [5], [7]], [[0, 4], [2], [1], [3], [6], [5, 7]], [[0], [4], [2], [1, 3], [6], [5, 7]], [[0], [4], [2], [1], [3, 6], [5, 7]], [[0, 4], [2], [1, 3, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch240.2.2.2.2

def out245 : List Schedule := []

def out246 : List Schedule := []

def out247 : List Schedule := []

def out248 : List Schedule := []

def out249 : List Schedule := [[[[1], [4], [2, 6], [0, 3, 7], [5]], [[1, 4, 6], [2, 7], [3], [0], [5]], [[6], [4], [1, 7], [2], [3], [0, 5]], [[6], [4, 7], [1, 2, 3, 5], [0]], [[6, 7], [4, 5], [3], [2], [1], [0]]]]

private theorem checkedBatch245 :
    (decide (fastSearch 2 10 [4, 1, 2, 6, 0, 3, 5, 7] = out245) = true) ∧
    (decide (fastSearch 2 10 [4, 1, 2, 0, 6, 5, 3, 7] = out246) = true) ∧
    (decide (fastSearch 2 10 [1, 4, 2, 6, 0, 5, 3, 7] = out247) = true) ∧
    (decide (fastSearch 2 10 [4, 1, 2, 0, 6, 3, 7, 5] = out248) = true) ∧
    (decide (fastSearch 2 10 [1, 4, 2, 6, 0, 3, 7, 5] = out249) = true) := by decide +kernel

theorem checked245 : fastSearch 2 10 [4, 1, 2, 6, 0, 3, 5, 7] = out245 :=
  of_decide_eq_true checkedBatch245.1

theorem checked246 : fastSearch 2 10 [4, 1, 2, 0, 6, 5, 3, 7] = out246 :=
  of_decide_eq_true checkedBatch245.2.1

theorem checked247 : fastSearch 2 10 [1, 4, 2, 6, 0, 5, 3, 7] = out247 :=
  of_decide_eq_true checkedBatch245.2.2.1

theorem checked248 : fastSearch 2 10 [4, 1, 2, 0, 6, 3, 7, 5] = out248 :=
  of_decide_eq_true checkedBatch245.2.2.2.1

theorem checked249 : fastSearch 2 10 [1, 4, 2, 6, 0, 3, 7, 5] = out249 :=
  of_decide_eq_true checkedBatch245.2.2.2.2

def out250 : List Schedule := []

def out251 : List Schedule := []

def out253 : List Schedule := []

def out254 : List Schedule := []

private theorem checkedBatch250 :
    (decide (fastSearch 2 10 [1, 4, 2, 0, 6, 7, 5, 3] = out250) = true) ∧
    (decide (fastSearch 2 10 [4, 1, 2, 6, 0, 7, 5, 3] = out251) = true) ∧
    (decide (fastNext 2 [1, 4, 2, 0, 6, 3, 5, 7] = [[[1, 4], [2], [0, 6], [3], [5], [7]],
      [[1, 4], [2], [0], [6], [3, 5], [7]],
      [[1], [4], [2], [0, 6], [3, 5], [7]],
      [[1, 4], [2], [0], [6], [3], [5, 7]],
      [[1], [4], [2], [0, 6], [3], [5, 7]],
      [[1], [4], [2], [0], [6], [3, 5, 7]],
      [[1, 4], [2], [0, 6], [3, 5, 7]]]) = true) ∧
    (decide (fastSearch 2 11 [1, 0, 2, 6, 4, 5, 3, 7] = out253) = true) ∧
    (decide (fastSearch 2 11 [1, 6, 4, 2, 0, 5, 3, 7] = out254) = true) := by decide +kernel

theorem checked250 : fastSearch 2 10 [1, 4, 2, 0, 6, 7, 5, 3] = out250 :=
  of_decide_eq_true checkedBatch250.1

theorem checked251 : fastSearch 2 10 [4, 1, 2, 6, 0, 7, 5, 3] = out251 :=
  of_decide_eq_true checkedBatch250.2.1

theorem next252 : fastNext 2 [1, 4, 2, 0, 6, 3, 5, 7] = [[[1, 4], [2], [0, 6], [3], [5], [7]], [[1, 4], [2], [0], [6], [3, 5], [7]], [[1], [4], [2], [0, 6], [3, 5], [7]], [[1, 4], [2], [0], [6], [3], [5, 7]], [[1], [4], [2], [0, 6], [3], [5, 7]], [[1], [4], [2], [0], [6], [3, 5, 7]], [[1, 4], [2], [0, 6], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch250.2.2.1

theorem checked253 : fastSearch 2 11 [1, 0, 2, 6, 4, 5, 3, 7] = out253 :=
  of_decide_eq_true checkedBatch250.2.2.2.1

theorem checked254 : fastSearch 2 11 [1, 6, 4, 2, 0, 5, 3, 7] = out254 :=
  of_decide_eq_true checkedBatch250.2.2.2.2

def out255 : List Schedule := []

def out256 : List Schedule := []

def out257 : List Schedule := []

def out258 : List Schedule := []

def out259 : List Schedule := []

private theorem checkedBatch255 :
    (decide (fastSearch 2 11 [1, 0, 2, 6, 4, 3, 7, 5] = out255) = true) ∧
    (decide (fastSearch 2 11 [1, 6, 4, 2, 0, 3, 7, 5] = out256) = true) ∧
    (decide (fastSearch 2 11 [1, 0, 2, 4, 6, 7, 5, 3] = out257) = true) ∧
    (decide (fastSearch 2 11 [1, 2, 0, 4, 6, 7, 5, 3] = out258) = true) ∧
    (decide (fastSearch 2 11 [1, 0, 4, 2, 6, 7, 5, 3] = out259) = true) := by decide +kernel

theorem checked255 : fastSearch 2 11 [1, 0, 2, 6, 4, 3, 7, 5] = out255 :=
  of_decide_eq_true checkedBatch255.1

theorem checked256 : fastSearch 2 11 [1, 6, 4, 2, 0, 3, 7, 5] = out256 :=
  of_decide_eq_true checkedBatch255.2.1

theorem checked257 : fastSearch 2 11 [1, 0, 2, 4, 6, 7, 5, 3] = out257 :=
  of_decide_eq_true checkedBatch255.2.2.1

theorem checked258 : fastSearch 2 11 [1, 2, 0, 4, 6, 7, 5, 3] = out258 :=
  of_decide_eq_true checkedBatch255.2.2.2.1

theorem checked259 : fastSearch 2 11 [1, 0, 4, 2, 6, 7, 5, 3] = out259 :=
  of_decide_eq_true checkedBatch255.2.2.2.2

end MarkedDeterminantCoverage2
