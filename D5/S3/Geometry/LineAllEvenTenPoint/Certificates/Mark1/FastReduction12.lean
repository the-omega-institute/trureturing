/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction12
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction12.checked240
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out240 : List Schedule := []

def out241 : List Schedule := []

def out242 : List Schedule := []

def out244 : List Schedule := []

private theorem checkedBatch240 :
    (decide (fastSearch 1 11 [3, 1, 0, 4, 7, 6, 2, 5] = out240) = true) ∧
    (decide (fastSearch 1 11 [0, 4, 3, 1, 7, 6, 2, 5] = out241) = true) ∧
    (decide (fastSearch 1 11 [4, 3, 1, 0, 7, 6, 2, 5] = out242) = true) ∧
    (decide (fastNext 1 [0, 1, 3, 4, 2, 6, 7, 5] = [[[0, 1, 3], [4], [2], [6], [7], [5]],
      [[0], [1], [3, 4], [2, 6], [7], [5]],
      [[0, 1, 3, 4], [2, 6], [7], [5]],
      [[0], [1], [3, 4], [2], [6, 7], [5]],
      [[0, 1, 3, 4], [2], [6, 7], [5]],
      [[0], [1], [3], [4], [2, 6, 7], [5]],
      [[0, 1], [3], [4], [2, 6, 7], [5]],
      [[0], [1, 3], [4], [2, 6, 7], [5]],
      [[0, 1, 3], [4], [2, 6, 7], [5]],
      [[0], [1, 3, 4], [2, 6, 7], [5]],
      [[0, 1, 3, 4], [2, 6, 7], [5]]]) = true) ∧
    (decide (fastSearch 1 12 [3, 1, 0, 4, 2, 6, 7, 5] = out244) = true) := by decide +kernel

theorem checked240 : fastSearch 1 11 [3, 1, 0, 4, 7, 6, 2, 5] = out240 :=
  of_decide_eq_true checkedBatch240.1

theorem checked241 : fastSearch 1 11 [0, 4, 3, 1, 7, 6, 2, 5] = out241 :=
  of_decide_eq_true checkedBatch240.2.1

theorem checked242 : fastSearch 1 11 [4, 3, 1, 0, 7, 6, 2, 5] = out242 :=
  of_decide_eq_true checkedBatch240.2.2.1

theorem next243 : fastNext 1 [0, 1, 3, 4, 2, 6, 7, 5] = [[[0, 1, 3], [4], [2], [6], [7], [5]], [[0], [1], [3, 4], [2, 6], [7], [5]], [[0, 1, 3, 4], [2, 6], [7], [5]], [[0], [1], [3, 4], [2], [6, 7], [5]], [[0, 1, 3, 4], [2], [6, 7], [5]], [[0], [1], [3], [4], [2, 6, 7], [5]], [[0, 1], [3], [4], [2, 6, 7], [5]], [[0], [1, 3], [4], [2, 6, 7], [5]], [[0, 1, 3], [4], [2, 6, 7], [5]], [[0], [1, 3, 4], [2, 6, 7], [5]], [[0, 1, 3, 4], [2, 6, 7], [5]]] :=
  of_decide_eq_true checkedBatch240.2.2.2.1

theorem checked244 : fastSearch 1 12 [3, 1, 0, 4, 2, 6, 7, 5] = out244 :=
  of_decide_eq_true checkedBatch240.2.2.2.2

def out245 : List Schedule := []

def out246 : List Schedule := []

def out247 : List Schedule := []

def out248 : List Schedule := []

def out249 : List Schedule := []

private theorem checkedBatch245 :
    (decide (fastSearch 1 11 [3, 1, 0, 2, 6, 4, 7, 5] = out245) = true) ∧
    (decide (fastSearch 1 10 [3, 1, 0, 6, 2, 7, 4, 5] = out246) = true) ∧
    (decide (fastSearch 1 10 [0, 1, 6, 3, 7, 2, 4, 5] = out247) = true) ∧
    (decide (fastSearch 1 10 [6, 3, 1, 0, 7, 2, 4, 5] = out248) = true) ∧
    (decide (fastSearch 1 10 [0, 1, 6, 3, 2, 7, 5, 4] = out249) = true) := by decide +kernel

theorem checked245 : fastSearch 1 11 [3, 1, 0, 2, 6, 4, 7, 5] = out245 :=
  of_decide_eq_true checkedBatch245.1

theorem checked246 : fastSearch 1 10 [3, 1, 0, 6, 2, 7, 4, 5] = out246 :=
  of_decide_eq_true checkedBatch245.2.1

theorem checked247 : fastSearch 1 10 [0, 1, 6, 3, 7, 2, 4, 5] = out247 :=
  of_decide_eq_true checkedBatch245.2.2.1

theorem checked248 : fastSearch 1 10 [6, 3, 1, 0, 7, 2, 4, 5] = out248 :=
  of_decide_eq_true checkedBatch245.2.2.2.1

theorem checked249 : fastSearch 1 10 [0, 1, 6, 3, 2, 7, 5, 4] = out249 :=
  of_decide_eq_true checkedBatch245.2.2.2.2

def out250 : List Schedule := []

def out251 : List Schedule := []

def out252 : List Schedule := []

def out253 : List Schedule := []

def out254 : List Schedule := []

private theorem checkedBatch250 :
    (decide (fastSearch 1 10 [6, 3, 1, 0, 2, 7, 5, 4] = out250) = true) ∧
    (decide (fastSearch 1 10 [0, 1, 3, 6, 7, 2, 5, 4] = out251) = true) ∧
    (decide (fastSearch 1 10 [3, 1, 0, 6, 7, 2, 5, 4] = out252) = true) ∧
    (decide (fastSearch 1 10 [1, 0, 6, 3, 7, 2, 5, 4] = out253) = true) ∧
    (decide (fastSearch 1 10 [0, 6, 3, 1, 7, 2, 5, 4] = out254) = true) := by decide +kernel

theorem checked250 : fastSearch 1 10 [6, 3, 1, 0, 2, 7, 5, 4] = out250 :=
  of_decide_eq_true checkedBatch250.1

theorem checked251 : fastSearch 1 10 [0, 1, 3, 6, 7, 2, 5, 4] = out251 :=
  of_decide_eq_true checkedBatch250.2.1

theorem checked252 : fastSearch 1 10 [3, 1, 0, 6, 7, 2, 5, 4] = out252 :=
  of_decide_eq_true checkedBatch250.2.2.1

theorem checked253 : fastSearch 1 10 [1, 0, 6, 3, 7, 2, 5, 4] = out253 :=
  of_decide_eq_true checkedBatch250.2.2.2.1

theorem checked254 : fastSearch 1 10 [0, 6, 3, 1, 7, 2, 5, 4] = out254 :=
  of_decide_eq_true checkedBatch250.2.2.2.2

def out255 : List Schedule := []

def out257 : List Schedule := []

def out259 : List Schedule := []

private theorem checkedBatch255 :
    (decide (fastSearch 1 10 [6, 3, 1, 0, 7, 2, 5, 4] = out255) = true) ∧
    (decide (fastNext 1 [0, 1, 3, 6, 2, 7, 4, 5] = [[[0, 1, 3], [6], [2], [7], [4], [5]],
      [[0], [1], [3, 6], [2, 7], [4], [5]],
      [[0, 1, 3, 6], [2, 7], [4], [5]],
      [[0], [1], [3, 6], [2], [7], [4, 5]],
      [[0, 1, 3, 6], [2], [7], [4, 5]],
      [[0], [1], [3], [6], [2, 7], [4, 5]],
      [[0, 1, 3], [6], [2, 7], [4, 5]],
      [[0, 1], [3, 6], [2, 7], [4, 5]],
      [[0], [1, 3, 6], [2, 7], [4, 5]],
      [[0, 1, 3, 6], [2, 7], [4, 5]]]) = true) ∧
    (decide (fastSearch 1 11 [3, 1, 0, 6, 2, 7, 4, 5] = out257) = true) ∧
    (decide (fastNext 1 [0, 1, 3, 2, 6, 4, 7, 5] = [[[0, 1, 3], [2], [6], [4], [7], [5]],
      [[0], [1], [3], [2, 6], [4, 7], [5]],
      [[0, 1, 3], [2, 6], [4, 7], [5]]]) = true) ∧
    (decide (fastSearch 1 12 [3, 1, 0, 2, 6, 4, 7, 5] = out259) = true) := by decide +kernel

theorem checked255 : fastSearch 1 10 [6, 3, 1, 0, 7, 2, 5, 4] = out255 :=
  of_decide_eq_true checkedBatch255.1

theorem next256 : fastNext 1 [0, 1, 3, 6, 2, 7, 4, 5] = [[[0, 1, 3], [6], [2], [7], [4], [5]], [[0], [1], [3, 6], [2, 7], [4], [5]], [[0, 1, 3, 6], [2, 7], [4], [5]], [[0], [1], [3, 6], [2], [7], [4, 5]], [[0, 1, 3, 6], [2], [7], [4, 5]], [[0], [1], [3], [6], [2, 7], [4, 5]], [[0, 1, 3], [6], [2, 7], [4, 5]], [[0, 1], [3, 6], [2, 7], [4, 5]], [[0], [1, 3, 6], [2, 7], [4, 5]], [[0, 1, 3, 6], [2, 7], [4, 5]]] :=
  of_decide_eq_true checkedBatch255.2.1

theorem checked257 : fastSearch 1 11 [3, 1, 0, 6, 2, 7, 4, 5] = out257 :=
  of_decide_eq_true checkedBatch255.2.2.1

theorem next258 : fastNext 1 [0, 1, 3, 2, 6, 4, 7, 5] = [[[0, 1, 3], [2], [6], [4], [7], [5]], [[0], [1], [3], [2, 6], [4, 7], [5]], [[0, 1, 3], [2, 6], [4, 7], [5]]] :=
  of_decide_eq_true checkedBatch255.2.2.2.1

theorem checked259 : fastSearch 1 12 [3, 1, 0, 2, 6, 4, 7, 5] = out259 :=
  of_decide_eq_true checkedBatch255.2.2.2.2

end MarkedDeterminantCoverage1
