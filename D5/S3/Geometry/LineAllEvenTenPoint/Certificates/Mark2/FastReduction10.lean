/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction10
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction10.checked200
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out200 : List Schedule := []

def out201 : List Schedule := []

def out202 : List Schedule := []

def out204 : List Schedule := []

private theorem checkedBatch200 :
    (decide (fastSearch 2 11 [1, 2, 0, 6, 4, 7, 5, 3] = out200) = true) ∧
    (decide (fastSearch 2 11 [1, 0, 6, 2, 4, 7, 5, 3] = out201) = true) ∧
    (decide (fastSearch 2 11 [1, 6, 2, 0, 4, 7, 5, 3] = out202) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 6, 4, 3, 5, 7] = [[[1], [0, 2, 6], [4], [3], [5], [7]],
      [[1], [0], [2], [6], [4], [3, 5, 7]],
      [[1], [0, 2], [6], [4], [3, 5, 7]],
      [[1], [0], [2, 6], [4], [3, 5, 7]],
      [[1], [0, 2, 6], [4], [3, 5, 7]]]) = true) ∧
    (decide (fastSearch 2 11 [1, 2, 6, 0, 4, 5, 3, 7] = out204) = true) := by decide +kernel

theorem checked200 : fastSearch 2 11 [1, 2, 0, 6, 4, 7, 5, 3] = out200 :=
  of_decide_eq_true checkedBatch200.1

theorem checked201 : fastSearch 2 11 [1, 0, 6, 2, 4, 7, 5, 3] = out201 :=
  of_decide_eq_true checkedBatch200.2.1

theorem checked202 : fastSearch 2 11 [1, 6, 2, 0, 4, 7, 5, 3] = out202 :=
  of_decide_eq_true checkedBatch200.2.2.1

theorem next203 : fastNext 2 [1, 0, 2, 6, 4, 3, 5, 7] = [[[1], [0, 2, 6], [4], [3], [5], [7]], [[1], [0], [2], [6], [4], [3, 5, 7]], [[1], [0, 2], [6], [4], [3, 5, 7]], [[1], [0], [2, 6], [4], [3, 5, 7]], [[1], [0, 2, 6], [4], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch200.2.2.2.1

theorem checked204 : fastSearch 2 11 [1, 2, 6, 0, 4, 5, 3, 7] = out204 :=
  of_decide_eq_true checkedBatch200.2.2.2.2

def out205 : List Schedule := []

def out206 : List Schedule := []

def out208 : List Schedule := []

def out209 : List Schedule := []

private theorem checkedBatch205 :
    (decide (fastSearch 2 11 [1, 2, 6, 0, 4, 3, 7, 5] = out205) = true) ∧
    (decide (fastSearch 2 11 [2, 1, 0, 6, 4, 7, 5, 3] = out206) = true) ∧
    (decide (fastNext 2 [1, 2, 0, 6, 4, 3, 5, 7] = [[[1], [2], [0, 6], [4], [3, 5], [7]],
      [[1], [2], [0, 6], [4], [3], [5, 7]],
      [[1], [2], [0], [6], [4], [3, 5, 7]],
      [[1, 2], [0], [6], [4], [3, 5, 7]]]) = true) ∧
    (decide (fastSearch 2 12 [1, 6, 4, 3, 2, 0, 5, 7] = out208) = true) ∧
    (decide (fastSearch 2 11 [1, 4, 2, 0, 3, 6, 7, 5] = out209) = true) := by decide +kernel

theorem checked205 : fastSearch 2 11 [1, 2, 6, 0, 4, 3, 7, 5] = out205 :=
  of_decide_eq_true checkedBatch205.1

theorem checked206 : fastSearch 2 11 [2, 1, 0, 6, 4, 7, 5, 3] = out206 :=
  of_decide_eq_true checkedBatch205.2.1

theorem next207 : fastNext 2 [1, 2, 0, 6, 4, 3, 5, 7] = [[[1], [2], [0, 6], [4], [3, 5], [7]], [[1], [2], [0, 6], [4], [3], [5, 7]], [[1], [2], [0], [6], [4], [3, 5, 7]], [[1, 2], [0], [6], [4], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch205.2.2.1

theorem checked208 : fastSearch 2 12 [1, 6, 4, 3, 2, 0, 5, 7] = out208 :=
  of_decide_eq_true checkedBatch205.2.2.2.1

theorem checked209 : fastSearch 2 11 [1, 4, 2, 0, 3, 6, 7, 5] = out209 :=
  of_decide_eq_true checkedBatch205.2.2.2.2

def out210 : List Schedule := []

def out211 : List Schedule := []

def out212 : List Schedule := []

def out213 : List Schedule := []

private theorem checkedBatch210 :
    (decide (fastSearch 2 11 [1, 0, 2, 4, 7, 6, 3, 5] = out210) = true) ∧
    (decide (fastSearch 2 11 [1, 2, 0, 4, 7, 6, 3, 5] = out211) = true) ∧
    (decide (fastSearch 2 11 [1, 0, 4, 2, 7, 6, 3, 5] = out212) = true) ∧
    (decide (fastSearch 2 11 [1, 4, 2, 0, 7, 6, 3, 5] = out213) = true) ∧
    (decide (fastNext 2 [1, 0, 2, 4, 3, 6, 7, 5] = [[[1], [0, 2, 4], [3], [6], [7], [5]],
      [[1], [0], [2], [4], [3, 6, 7], [5]],
      [[1], [0, 2], [4], [3, 6, 7], [5]],
      [[1], [0], [2, 4], [3, 6, 7], [5]],
      [[1], [0, 2, 4], [3, 6, 7], [5]]]) = true) := by decide +kernel

theorem checked210 : fastSearch 2 11 [1, 0, 2, 4, 7, 6, 3, 5] = out210 :=
  of_decide_eq_true checkedBatch210.1

theorem checked211 : fastSearch 2 11 [1, 2, 0, 4, 7, 6, 3, 5] = out211 :=
  of_decide_eq_true checkedBatch210.2.1

theorem checked212 : fastSearch 2 11 [1, 0, 4, 2, 7, 6, 3, 5] = out212 :=
  of_decide_eq_true checkedBatch210.2.2.1

theorem checked213 : fastSearch 2 11 [1, 4, 2, 0, 7, 6, 3, 5] = out213 :=
  of_decide_eq_true checkedBatch210.2.2.2.1

theorem next214 : fastNext 2 [1, 0, 2, 4, 3, 6, 7, 5] = [[[1], [0, 2, 4], [3], [6], [7], [5]], [[1], [0], [2], [4], [3, 6, 7], [5]], [[1], [0, 2], [4], [3, 6, 7], [5]], [[1], [0], [2, 4], [3, 6, 7], [5]], [[1], [0, 2, 4], [3, 6, 7], [5]]] :=
  of_decide_eq_true checkedBatch210.2.2.2.2

def out215 : List Schedule := []

def out216 : List Schedule := []

def out217 : List Schedule := []

def out218 : List Schedule := []

def out219 : List Schedule := []

private theorem checkedBatch215 :
    (decide (fastSearch 2 12 [1, 4, 3, 2, 0, 6, 7, 5] = out215) = true) ∧
    (decide (fastSearch 2 9 [6, 1, 2, 3, 0, 7, 4, 5] = out216) = true) ∧
    (decide (fastSearch 2 9 [6, 1, 2, 0, 7, 3, 4, 5] = out217) = true) ∧
    (decide (fastSearch 2 9 [1, 6, 2, 7, 3, 0, 4, 5] = out218) = true) ∧
    (decide (fastSearch 2 9 [6, 1, 2, 0, 3, 7, 5, 4] = out219) = true) := by decide +kernel

theorem checked215 : fastSearch 2 12 [1, 4, 3, 2, 0, 6, 7, 5] = out215 :=
  of_decide_eq_true checkedBatch215.1

theorem checked216 : fastSearch 2 9 [6, 1, 2, 3, 0, 7, 4, 5] = out216 :=
  of_decide_eq_true checkedBatch215.2.1

theorem checked217 : fastSearch 2 9 [6, 1, 2, 0, 7, 3, 4, 5] = out217 :=
  of_decide_eq_true checkedBatch215.2.2.1

theorem checked218 : fastSearch 2 9 [1, 6, 2, 7, 3, 0, 4, 5] = out218 :=
  of_decide_eq_true checkedBatch215.2.2.2.1

theorem checked219 : fastSearch 2 9 [6, 1, 2, 0, 3, 7, 5, 4] = out219 :=
  of_decide_eq_true checkedBatch215.2.2.2.2

end MarkedDeterminantCoverage2
