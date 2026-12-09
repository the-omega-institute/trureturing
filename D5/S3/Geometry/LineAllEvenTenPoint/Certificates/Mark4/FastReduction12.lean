/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction12
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction12.checked240
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out240 : List Schedule := []

def out241 : List Schedule := []

def out242 : List Schedule := []

def out243 : List Schedule := []

def out244 : List Schedule := []

private theorem checkedBatch240 :
    (decide (fastSearch 4 11 [3, 2, 0, 5, 1, 4, 7, 6] = out240) = true) ∧
    (decide (fastSearch 4 11 [3, 0, 5, 2, 1, 4, 7, 6] = out241) = true) ∧
    (decide (fastSearch 4 11 [3, 5, 2, 0, 1, 7, 6, 4] = out242) = true) ∧
    (decide (fastSearch 4 11 [3, 2, 0, 5, 7, 6, 4, 1] = out243) = true) ∧
    (decide (fastSearch 4 11 [3, 0, 5, 2, 7, 6, 4, 1] = out244) = true) := by decide +kernel

theorem checked240 : fastSearch 4 11 [3, 2, 0, 5, 1, 4, 7, 6] = out240 :=
  of_decide_eq_true checkedBatch240.1

theorem checked241 : fastSearch 4 11 [3, 0, 5, 2, 1, 4, 7, 6] = out241 :=
  of_decide_eq_true checkedBatch240.2.1

theorem checked242 : fastSearch 4 11 [3, 5, 2, 0, 1, 7, 6, 4] = out242 :=
  of_decide_eq_true checkedBatch240.2.2.1

theorem checked243 : fastSearch 4 11 [3, 2, 0, 5, 7, 6, 4, 1] = out243 :=
  of_decide_eq_true checkedBatch240.2.2.2.1

theorem checked244 : fastSearch 4 11 [3, 0, 5, 2, 7, 6, 4, 1] = out244 :=
  of_decide_eq_true checkedBatch240.2.2.2.2

def out245 : List Schedule := []

def out247 : List Schedule := []

def out248 : List Schedule := []

def out249 : List Schedule := []

private theorem checkedBatch245 :
    (decide (fastSearch 4 11 [3, 5, 2, 0, 7, 6, 4, 1] = out245) = true) ∧
    (decide (fastNext 4 [3, 0, 2, 5, 1, 4, 6, 7] = [[[3], [0, 2, 5], [1], [4], [6], [7]],
      [[3], [0, 2, 5], [1, 4], [6], [7]],
      [[3], [0, 2, 5], [1], [4, 6], [7]],
      [[3], [0], [2], [5], [1, 4, 6], [7]],
      [[3], [0, 2, 5], [1, 4, 6], [7]],
      [[3], [0, 2], [5], [1], [4], [6, 7]],
      [[3], [0], [2, 5], [1], [4], [6, 7]],
      [[3], [0, 2, 5], [1], [4, 6, 7]],
      [[3], [0, 2], [5], [1, 4, 6, 7]],
      [[3], [0], [2, 5], [1, 4, 6, 7]],
      [[3], [0, 2, 5], [1, 4, 6, 7]]]) = true) ∧
    (decide (fastSearch 4 12 [3, 0, 2, 1, 5, 4, 7, 6] = out247) = true) ∧
    (decide (fastSearch 4 10 [3, 0, 5, 2, 7, 4, 1, 6] = out248) = true) ∧
    (decide (fastSearch 4 10 [3, 0, 2, 7, 5, 4, 1, 6] = out249) = true) := by decide +kernel

theorem checked245 : fastSearch 4 11 [3, 5, 2, 0, 7, 6, 4, 1] = out245 :=
  of_decide_eq_true checkedBatch245.1

theorem next246 : fastNext 4 [3, 0, 2, 5, 1, 4, 6, 7] = [[[3], [0, 2, 5], [1], [4], [6], [7]], [[3], [0, 2, 5], [1, 4], [6], [7]], [[3], [0, 2, 5], [1], [4, 6], [7]], [[3], [0], [2], [5], [1, 4, 6], [7]], [[3], [0, 2, 5], [1, 4, 6], [7]], [[3], [0, 2], [5], [1], [4], [6, 7]], [[3], [0], [2, 5], [1], [4], [6, 7]], [[3], [0, 2, 5], [1], [4, 6, 7]], [[3], [0, 2], [5], [1, 4, 6, 7]], [[3], [0], [2, 5], [1, 4, 6, 7]], [[3], [0, 2, 5], [1, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch245.2.1

theorem checked247 : fastSearch 4 12 [3, 0, 2, 1, 5, 4, 7, 6] = out247 :=
  of_decide_eq_true checkedBatch245.2.2.1

theorem checked248 : fastSearch 4 10 [3, 0, 5, 2, 7, 4, 1, 6] = out248 :=
  of_decide_eq_true checkedBatch245.2.2.2.1

theorem checked249 : fastSearch 4 10 [3, 0, 2, 7, 5, 4, 1, 6] = out249 :=
  of_decide_eq_true checkedBatch245.2.2.2.2

def out250 : List Schedule := []

def out251 : List Schedule := []

def out252 : List Schedule := []

def out253 : List Schedule := []

def out254 : List Schedule := []

private theorem checkedBatch250 :
    (decide (fastSearch 4 10 [0, 3, 7, 5, 2, 4, 1, 6] = out250) = true) ∧
    (decide (fastSearch 4 10 [3, 0, 2, 5, 7, 4, 6, 1] = out251) = true) ∧
    (decide (fastSearch 4 10 [0, 3, 5, 2, 7, 4, 6, 1] = out252) = true) ∧
    (decide (fastSearch 4 10 [0, 3, 2, 7, 5, 4, 6, 1] = out253) = true) ∧
    (decide (fastSearch 4 10 [3, 0, 7, 5, 2, 4, 6, 1] = out254) = true) := by decide +kernel

theorem checked250 : fastSearch 4 10 [0, 3, 7, 5, 2, 4, 1, 6] = out250 :=
  of_decide_eq_true checkedBatch250.1

theorem checked251 : fastSearch 4 10 [3, 0, 2, 5, 7, 4, 6, 1] = out251 :=
  of_decide_eq_true checkedBatch250.2.1

theorem checked252 : fastSearch 4 10 [0, 3, 5, 2, 7, 4, 6, 1] = out252 :=
  of_decide_eq_true checkedBatch250.2.2.1

theorem checked253 : fastSearch 4 10 [0, 3, 2, 7, 5, 4, 6, 1] = out253 :=
  of_decide_eq_true checkedBatch250.2.2.2.1

theorem checked254 : fastSearch 4 10 [3, 0, 7, 5, 2, 4, 6, 1] = out254 :=
  of_decide_eq_true checkedBatch250.2.2.2.2

def out256 : List Schedule := []

def out258 : List Schedule := []

def out259 : List Schedule := []

private theorem checkedBatch255 :
    (decide (fastNext 4 [0, 3, 2, 5, 7, 4, 1, 6] = [[[0, 3], [2, 5], [7], [4], [1], [6]],
      [[0, 3], [2], [5, 7], [4], [1], [6]],
      [[0], [3], [2, 5, 7], [4], [1], [6]],
      [[0, 3], [2], [5], [7], [4], [1, 6]],
      [[0], [3], [2, 5], [7], [4], [1, 6]],
      [[0], [3], [2], [5, 7], [4], [1, 6]],
      [[0, 3], [2, 5, 7], [4], [1, 6]]]) = true) ∧
    (decide (fastSearch 4 11 [3, 0, 5, 2, 7, 4, 1, 6] = out256) = true) ∧
    (decide (fastNext 4 [0, 3, 2, 5, 1, 4, 7, 6] = [[[0, 3], [2, 5], [1], [4], [7], [6]],
      [[0], [3], [2], [5], [1, 4, 7], [6]],
      [[0, 3], [2, 5], [1, 4, 7], [6]]]) = true) ∧
    (decide (fastSearch 4 11 [3, 2, 0, 5, 7, 1, 6, 4] = out258) = true) ∧
    (decide (fastSearch 4 11 [3, 0, 5, 2, 7, 1, 6, 4] = out259) = true) := by decide +kernel

theorem next255 : fastNext 4 [0, 3, 2, 5, 7, 4, 1, 6] = [[[0, 3], [2, 5], [7], [4], [1], [6]], [[0, 3], [2], [5, 7], [4], [1], [6]], [[0], [3], [2, 5, 7], [4], [1], [6]], [[0, 3], [2], [5], [7], [4], [1, 6]], [[0], [3], [2, 5], [7], [4], [1, 6]], [[0], [3], [2], [5, 7], [4], [1, 6]], [[0, 3], [2, 5, 7], [4], [1, 6]]] :=
  of_decide_eq_true checkedBatch255.1

theorem checked256 : fastSearch 4 11 [3, 0, 5, 2, 7, 4, 1, 6] = out256 :=
  of_decide_eq_true checkedBatch255.2.1

theorem next257 : fastNext 4 [0, 3, 2, 5, 1, 4, 7, 6] = [[[0, 3], [2, 5], [1], [4], [7], [6]], [[0], [3], [2], [5], [1, 4, 7], [6]], [[0, 3], [2, 5], [1, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch255.2.2.1

theorem checked258 : fastSearch 4 11 [3, 2, 0, 5, 7, 1, 6, 4] = out258 :=
  of_decide_eq_true checkedBatch255.2.2.2.1

theorem checked259 : fastSearch 4 11 [3, 0, 5, 2, 7, 1, 6, 4] = out259 :=
  of_decide_eq_true checkedBatch255.2.2.2.2

end MarkedDeterminantCoverage4
