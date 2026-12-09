/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction12
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction12.checked240
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out240 : List Schedule := []

def out242 : List Schedule := []

def out243 : List Schedule := []

def out244 : List Schedule := []

private theorem checkedBatch240 :
    (decide (fastSearch 5 10 [4, 2, 0, 7, 1, 5, 6, 3] = out240) = true) ∧
    (decide (fastNext 5 [0, 2, 4, 1, 7, 5, 3, 6] = [[[0, 2, 4], [1], [7], [5], [3], [6]],
      [[0, 2], [4], [1, 7], [5], [3], [6]],
      [[0], [2, 4], [1, 7], [5], [3], [6]],
      [[0, 2], [4], [1], [7], [5], [3, 6]],
      [[0], [2, 4], [1], [7], [5], [3, 6]],
      [[0], [2], [4], [1, 7], [5], [3, 6]],
      [[0, 2, 4], [1, 7], [5], [3, 6]]]) = true) ∧
    (decide (fastSearch 5 11 [4, 2, 0, 1, 7, 5, 3, 6] = out242) = true) ∧
    (decide (fastSearch 5 11 [2, 0, 4, 7, 5, 3, 1, 6] = out243) = true) ∧
    (decide (fastSearch 5 11 [0, 4, 2, 7, 5, 3, 1, 6] = out244) = true) := by decide +kernel

theorem checked240 : fastSearch 5 10 [4, 2, 0, 7, 1, 5, 6, 3] = out240 :=
  of_decide_eq_true checkedBatch240.1

theorem next241 : fastNext 5 [0, 2, 4, 1, 7, 5, 3, 6] = [[[0, 2, 4], [1], [7], [5], [3], [6]], [[0, 2], [4], [1, 7], [5], [3], [6]], [[0], [2, 4], [1, 7], [5], [3], [6]], [[0, 2], [4], [1], [7], [5], [3, 6]], [[0], [2, 4], [1], [7], [5], [3, 6]], [[0], [2], [4], [1, 7], [5], [3, 6]], [[0, 2, 4], [1, 7], [5], [3, 6]]] :=
  of_decide_eq_true checkedBatch240.2.1

theorem checked242 : fastSearch 5 11 [4, 2, 0, 1, 7, 5, 3, 6] = out242 :=
  of_decide_eq_true checkedBatch240.2.2.1

theorem checked243 : fastSearch 5 11 [2, 0, 4, 7, 5, 3, 1, 6] = out243 :=
  of_decide_eq_true checkedBatch240.2.2.2.1

theorem checked244 : fastSearch 5 11 [0, 4, 2, 7, 5, 3, 1, 6] = out244 :=
  of_decide_eq_true checkedBatch240.2.2.2.2

def out245 : List Schedule := []

def out247 : List Schedule := []

def out248 : List Schedule := []

def out249 : List Schedule := []

private theorem checkedBatch245 :
    (decide (fastSearch 5 11 [4, 2, 0, 7, 5, 3, 1, 6] = out245) = true) ∧
    (decide (fastNext 5 [0, 2, 4, 1, 3, 5, 7, 6] = [[[0, 2, 4], [1], [3], [5], [7], [6]],
      [[0, 2], [4], [1, 3], [5], [7], [6]],
      [[0], [2, 4], [1, 3], [5], [7], [6]],
      [[0, 2, 4], [1], [3, 5], [7], [6]],
      [[0, 2, 4], [1, 3, 5], [7], [6]],
      [[0, 2, 4], [1], [3], [5, 7], [6]],
      [[0], [2], [4], [1], [3, 5, 7], [6]],
      [[0, 2, 4], [1], [3, 5, 7], [6]],
      [[0, 2], [4], [1, 3, 5, 7], [6]],
      [[0], [2, 4], [1, 3, 5, 7], [6]],
      [[0, 2, 4], [1, 3, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 5 10 [4, 2, 1, 0, 5, 7, 3, 6] = out247) = true) ∧
    (decide (fastSearch 5 10 [2, 4, 0, 7, 5, 1, 3, 6] = out248) = true) ∧
    (decide (fastSearch 5 10 [4, 2, 7, 5, 1, 0, 3, 6] = out249) = true) := by decide +kernel

theorem checked245 : fastSearch 5 11 [4, 2, 0, 7, 5, 3, 1, 6] = out245 :=
  of_decide_eq_true checkedBatch245.1

theorem next246 : fastNext 5 [0, 2, 4, 1, 3, 5, 7, 6] = [[[0, 2, 4], [1], [3], [5], [7], [6]], [[0, 2], [4], [1, 3], [5], [7], [6]], [[0], [2, 4], [1, 3], [5], [7], [6]], [[0, 2, 4], [1], [3, 5], [7], [6]], [[0, 2, 4], [1, 3, 5], [7], [6]], [[0, 2, 4], [1], [3], [5, 7], [6]], [[0], [2], [4], [1], [3, 5, 7], [6]], [[0, 2, 4], [1], [3, 5, 7], [6]], [[0, 2], [4], [1, 3, 5, 7], [6]], [[0], [2, 4], [1, 3, 5, 7], [6]], [[0, 2, 4], [1, 3, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch245.2.1

theorem checked247 : fastSearch 5 10 [4, 2, 1, 0, 5, 7, 3, 6] = out247 :=
  of_decide_eq_true checkedBatch245.2.2.1

theorem checked248 : fastSearch 5 10 [2, 4, 0, 7, 5, 1, 3, 6] = out248 :=
  of_decide_eq_true checkedBatch245.2.2.2.1

theorem checked249 : fastSearch 5 10 [4, 2, 7, 5, 1, 0, 3, 6] = out249 :=
  of_decide_eq_true checkedBatch245.2.2.2.2

def out250 : List Schedule := []

def out251 : List Schedule := []

def out252 : List Schedule := []

def out253 : List Schedule := []

def out254 : List Schedule := []

private theorem checkedBatch250 :
    (decide (fastSearch 5 10 [4, 2, 0, 1, 5, 7, 6, 3] = out250) = true) ∧
    (decide (fastSearch 5 10 [2, 4, 1, 0, 5, 7, 6, 3] = out251) = true) ∧
    (decide (fastSearch 5 10 [4, 2, 5, 1, 0, 7, 6, 3] = out252) = true) ∧
    (decide (fastSearch 5 10 [4, 2, 1, 0, 7, 5, 6, 3] = out253) = true) ∧
    (decide (fastSearch 5 10 [4, 2, 0, 7, 5, 1, 6, 3] = out254) = true) := by decide +kernel

theorem checked250 : fastSearch 5 10 [4, 2, 0, 1, 5, 7, 6, 3] = out250 :=
  of_decide_eq_true checkedBatch250.1

theorem checked251 : fastSearch 5 10 [2, 4, 1, 0, 5, 7, 6, 3] = out251 :=
  of_decide_eq_true checkedBatch250.2.1

theorem checked252 : fastSearch 5 10 [4, 2, 5, 1, 0, 7, 6, 3] = out252 :=
  of_decide_eq_true checkedBatch250.2.2.1

theorem checked253 : fastSearch 5 10 [4, 2, 1, 0, 7, 5, 6, 3] = out253 :=
  of_decide_eq_true checkedBatch250.2.2.2.1

theorem checked254 : fastSearch 5 10 [4, 2, 0, 7, 5, 1, 6, 3] = out254 :=
  of_decide_eq_true checkedBatch250.2.2.2.2

def out255 : List Schedule := []

def out256 : List Schedule := []

def out259 : List Schedule := []

private theorem checkedBatch255 :
    (decide (fastSearch 5 10 [2, 4, 7, 5, 1, 0, 6, 3] = out255) = true) ∧
    (decide (fastSearch 5 10 [4, 2, 7, 5, 1, 0, 6, 3] = out256) = true) ∧
    (decide (fastNext 5 [2, 4, 0, 1, 5, 7, 3, 6] = [[[2, 4], [0, 1], [5], [7], [3], [6]],
      [[2], [4], [0], [1, 5, 7], [3], [6]],
      [[2, 4], [0, 1, 5, 7], [3], [6]],
      [[2, 4], [0], [1], [5], [7], [3, 6]],
      [[2], [4], [0, 1], [5], [7], [3, 6]],
      [[2, 4], [0, 1, 5], [7], [3, 6]],
      [[2, 4], [0, 1], [5, 7], [3, 6]],
      [[2, 4], [0], [1, 5, 7], [3, 6]],
      [[2], [4], [0, 1, 5, 7], [3, 6]],
      [[2, 4], [0, 1, 5, 7], [3, 6]]]) = true) ∧
    (decide (fastNext 5 [2, 0, 4, 1, 5, 3, 7, 6] = [[[2], [0, 4], [1], [5], [3, 7], [6]]]) = true) ∧
    (decide (fastSearch 5 10 [4, 2, 1, 0, 7, 3, 6, 5] = out259) = true) := by decide +kernel

theorem checked255 : fastSearch 5 10 [2, 4, 7, 5, 1, 0, 6, 3] = out255 :=
  of_decide_eq_true checkedBatch255.1

theorem checked256 : fastSearch 5 10 [4, 2, 7, 5, 1, 0, 6, 3] = out256 :=
  of_decide_eq_true checkedBatch255.2.1

theorem next257 : fastNext 5 [2, 4, 0, 1, 5, 7, 3, 6] = [[[2, 4], [0, 1], [5], [7], [3], [6]], [[2], [4], [0], [1, 5, 7], [3], [6]], [[2, 4], [0, 1, 5, 7], [3], [6]], [[2, 4], [0], [1], [5], [7], [3, 6]], [[2], [4], [0, 1], [5], [7], [3, 6]], [[2, 4], [0, 1, 5], [7], [3, 6]], [[2, 4], [0, 1], [5, 7], [3, 6]], [[2, 4], [0], [1, 5, 7], [3, 6]], [[2], [4], [0, 1, 5, 7], [3, 6]], [[2, 4], [0, 1, 5, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch255.2.2.1

theorem next258 : fastNext 5 [2, 0, 4, 1, 5, 3, 7, 6] = [[[2], [0, 4], [1], [5], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch255.2.2.2.1

theorem checked259 : fastSearch 5 10 [4, 2, 1, 0, 7, 3, 6, 5] = out259 :=
  of_decide_eq_true checkedBatch255.2.2.2.2

end MarkedDeterminantCoverage5
