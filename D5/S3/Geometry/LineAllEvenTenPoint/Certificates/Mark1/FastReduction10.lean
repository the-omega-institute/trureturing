/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction10
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction10.checked200
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out200 : List Schedule := []

def out203 : List Schedule := []

private theorem checkedBatch200 :
    (decide (fastSearch 1 10 [1, 0, 5, 4, 7, 2, 6, 3] = out200) = true) ∧
    (decide (fastNext 1 [1, 0, 5, 4, 2, 7, 3, 6] = [[[1], [0, 5], [4], [2, 7], [3], [6]],
      [[1], [0, 5], [4], [2], [7], [3, 6]],
      [[1], [0], [5], [4], [2, 7], [3, 6]]]) = true) ∧
    (decide (fastNext 1 [1, 0, 5, 2, 4, 3, 7, 6] = [[[1], [0, 5], [2, 4], [3], [7], [6]],
      [[1], [0, 5], [2], [4], [3, 7], [6]],
      [[1], [0], [5], [2, 4], [3, 7], [6]]]) = true) ∧
    (decide (fastSearch 1 12 [1, 5, 2, 0, 4, 7, 6, 3] = out203) = true) ∧
    (decide (fastNext 1 [1, 0, 2, 5, 4, 3, 6, 7] = [[[1], [0, 2, 5], [4], [3], [6], [7]],
      [[1], [0, 2], [5], [4], [3, 6], [7]],
      [[1], [0], [2, 5], [4], [3, 6], [7]],
      [[1], [0, 2], [5], [4], [3], [6, 7]],
      [[1], [0], [2, 5], [4], [3], [6, 7]],
      [[1], [0], [2], [5], [4], [3, 6, 7]],
      [[1], [0, 2, 5], [4], [3, 6, 7]]]) = true) := by decide +kernel

theorem checked200 : fastSearch 1 10 [1, 0, 5, 4, 7, 2, 6, 3] = out200 :=
  of_decide_eq_true checkedBatch200.1

theorem next201 : fastNext 1 [1, 0, 5, 4, 2, 7, 3, 6] = [[[1], [0, 5], [4], [2, 7], [3], [6]], [[1], [0, 5], [4], [2], [7], [3, 6]], [[1], [0], [5], [4], [2, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch200.2.1

theorem next202 : fastNext 1 [1, 0, 5, 2, 4, 3, 7, 6] = [[[1], [0, 5], [2, 4], [3], [7], [6]], [[1], [0, 5], [2], [4], [3, 7], [6]], [[1], [0], [5], [2, 4], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch200.2.2.1

theorem checked203 : fastSearch 1 12 [1, 5, 2, 0, 4, 7, 6, 3] = out203 :=
  of_decide_eq_true checkedBatch200.2.2.2.1

theorem next204 : fastNext 1 [1, 0, 2, 5, 4, 3, 6, 7] = [[[1], [0, 2, 5], [4], [3], [6], [7]], [[1], [0, 2], [5], [4], [3, 6], [7]], [[1], [0], [2, 5], [4], [3, 6], [7]], [[1], [0, 2], [5], [4], [3], [6, 7]], [[1], [0], [2, 5], [4], [3], [6, 7]], [[1], [0], [2], [5], [4], [3, 6, 7]], [[1], [0, 2, 5], [4], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch200.2.2.2.2

def out205 : List Schedule := []

def out206 : List Schedule := []

def out207 : List Schedule := []

def out208 : List Schedule := []

def out209 : List Schedule := []

private theorem checkedBatch205 :
    (decide (fastSearch 1 13 [0, 2, 1, 5, 4, 3, 6, 7] = out205) = true) ∧
    (decide (fastSearch 1 13 [2, 1, 0, 5, 4, 3, 6, 7] = out206) = true) ∧
    (decide (fastSearch 1 13 [1, 0, 5, 4, 3, 2, 6, 7] = out207) = true) ∧
    (decide (fastSearch 1 13 [0, 5, 4, 3, 2, 1, 6, 7] = out208) = true) ∧
    (decide (fastSearch 1 13 [5, 4, 3, 2, 1, 0, 6, 7] = out209) = true) := by decide +kernel

theorem checked205 : fastSearch 1 13 [0, 2, 1, 5, 4, 3, 6, 7] = out205 :=
  of_decide_eq_true checkedBatch205.1

theorem checked206 : fastSearch 1 13 [2, 1, 0, 5, 4, 3, 6, 7] = out206 :=
  of_decide_eq_true checkedBatch205.2.1

theorem checked207 : fastSearch 1 13 [1, 0, 5, 4, 3, 2, 6, 7] = out207 :=
  of_decide_eq_true checkedBatch205.2.2.1

theorem checked208 : fastSearch 1 13 [0, 5, 4, 3, 2, 1, 6, 7] = out208 :=
  of_decide_eq_true checkedBatch205.2.2.2.1

theorem checked209 : fastSearch 1 13 [5, 4, 3, 2, 1, 0, 6, 7] = out209 :=
  of_decide_eq_true checkedBatch205.2.2.2.2

def out210 : List Schedule := []

def out211 : List Schedule := []

def out212 : List Schedule := []

def out213 : List Schedule := []

def out214 : List Schedule := []

private theorem checkedBatch210 :
    (decide (fastSearch 1 12 [3, 1, 0, 2, 4, 6, 5, 7] = out210) = true) ∧
    (decide (fastSearch 1 11 [3, 1, 0, 6, 4, 2, 5, 7] = out211) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 6, 3, 4, 5, 2, 7] = out212) = true) ∧
    (decide (fastSearch 1 11 [6, 3, 1, 0, 4, 5, 2, 7] = out213) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 6, 3, 4, 2, 7, 5] = out214) = true) := by decide +kernel

theorem checked210 : fastSearch 1 12 [3, 1, 0, 2, 4, 6, 5, 7] = out210 :=
  of_decide_eq_true checkedBatch210.1

theorem checked211 : fastSearch 1 11 [3, 1, 0, 6, 4, 2, 5, 7] = out211 :=
  of_decide_eq_true checkedBatch210.2.1

theorem checked212 : fastSearch 1 11 [0, 1, 6, 3, 4, 5, 2, 7] = out212 :=
  of_decide_eq_true checkedBatch210.2.2.1

theorem checked213 : fastSearch 1 11 [6, 3, 1, 0, 4, 5, 2, 7] = out213 :=
  of_decide_eq_true checkedBatch210.2.2.2.1

theorem checked214 : fastSearch 1 11 [0, 1, 6, 3, 4, 2, 7, 5] = out214 :=
  of_decide_eq_true checkedBatch210.2.2.2.2

def out215 : List Schedule := []

def out216 : List Schedule := []

def out217 : List Schedule := []

def out218 : List Schedule := []

def out219 : List Schedule := []

private theorem checkedBatch215 :
    (decide (fastSearch 1 11 [6, 3, 1, 0, 4, 2, 7, 5] = out215) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 3, 6, 4, 7, 5, 2] = out216) = true) ∧
    (decide (fastSearch 1 11 [1, 0, 3, 6, 4, 7, 5, 2] = out217) = true) ∧
    (decide (fastSearch 1 11 [0, 3, 1, 6, 4, 7, 5, 2] = out218) = true) ∧
    (decide (fastSearch 1 11 [3, 1, 0, 6, 4, 7, 5, 2] = out219) = true) := by decide +kernel

theorem checked215 : fastSearch 1 11 [6, 3, 1, 0, 4, 2, 7, 5] = out215 :=
  of_decide_eq_true checkedBatch215.1

theorem checked216 : fastSearch 1 11 [0, 1, 3, 6, 4, 7, 5, 2] = out216 :=
  of_decide_eq_true checkedBatch215.2.1

theorem checked217 : fastSearch 1 11 [1, 0, 3, 6, 4, 7, 5, 2] = out217 :=
  of_decide_eq_true checkedBatch215.2.2.1

theorem checked218 : fastSearch 1 11 [0, 3, 1, 6, 4, 7, 5, 2] = out218 :=
  of_decide_eq_true checkedBatch215.2.2.2.1

theorem checked219 : fastSearch 1 11 [3, 1, 0, 6, 4, 7, 5, 2] = out219 :=
  of_decide_eq_true checkedBatch215.2.2.2.2

end MarkedDeterminantCoverage1
