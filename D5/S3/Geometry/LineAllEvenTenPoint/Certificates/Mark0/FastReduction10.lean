/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction10
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction10.checked200
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out200 : List Schedule := []

def out201 : List Schedule := []

def out204 : List Schedule := []

private theorem checkedBatch200 :
    (decide (fastSearch 0 10 [0, 2, 1, 5, 7, 4, 6, 3] = out200) = true) ∧
    (decide (fastSearch 0 10 [2, 0, 5, 1, 7, 4, 6, 3] = out201) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 5, 4, 7, 3, 6] = [[[0], [2], [1, 5], [4, 7], [3], [6]],
      [[0], [2], [1, 5], [4], [7], [3, 6]],
      [[0], [2], [1], [5], [4, 7], [3, 6]],
      [[0, 2], [1, 5], [4, 7], [3, 6]]]) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 4, 5, 3, 7, 6] = [[[0], [2], [1, 4, 5], [3], [7], [6]],
      [[0, 2], [1, 4, 5], [3], [7], [6]],
      [[0], [2], [1, 4], [5], [3, 7], [6]],
      [[0], [2], [1], [4, 5], [3, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 12 [2, 0, 4, 1, 5, 3, 7, 6] = out204) = true) := by decide +kernel

theorem checked200 : fastSearch 0 10 [0, 2, 1, 5, 7, 4, 6, 3] = out200 :=
  of_decide_eq_true checkedBatch200.1

theorem checked201 : fastSearch 0 10 [2, 0, 5, 1, 7, 4, 6, 3] = out201 :=
  of_decide_eq_true checkedBatch200.2.1

theorem next202 : fastNext 0 [0, 2, 1, 5, 4, 7, 3, 6] = [[[0], [2], [1, 5], [4, 7], [3], [6]], [[0], [2], [1, 5], [4], [7], [3, 6]], [[0], [2], [1], [5], [4, 7], [3, 6]], [[0, 2], [1, 5], [4, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch200.2.2.1

theorem next203 : fastNext 0 [0, 2, 1, 4, 5, 3, 7, 6] = [[[0], [2], [1, 4, 5], [3], [7], [6]], [[0, 2], [1, 4, 5], [3], [7], [6]], [[0], [2], [1, 4], [5], [3, 7], [6]], [[0], [2], [1], [4, 5], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch200.2.2.2.1

theorem checked204 : fastSearch 0 12 [2, 0, 4, 1, 5, 3, 7, 6] = out204 :=
  of_decide_eq_true checkedBatch200.2.2.2.2

def out205 : List Schedule := []

def out206 : List Schedule := []

def out207 : List Schedule := []

def out208 : List Schedule := []

private theorem checkedBatch205 :
    (decide (fastSearch 0 10 [0, 4, 2, 7, 1, 3, 6, 5] = out205) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 2, 1, 7, 6, 3, 5] = out206) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 4, 7, 1, 6, 3, 5] = out207) = true) ∧
    (decide (fastSearch 0 10 [4, 2, 0, 7, 1, 6, 3, 5] = out208) = true) ∧
    (decide (fastNext 0 [0, 2, 4, 1, 7, 3, 6, 5] = [[[0], [2, 4], [1, 7], [3], [6], [5]],
      [[0], [2, 4], [1], [7], [3, 6], [5]],
      [[0], [2], [4], [1, 7], [3, 6], [5]],
      [[0, 2, 4], [1, 7], [3, 6], [5]]]) = true) := by decide +kernel

theorem checked205 : fastSearch 0 10 [0, 4, 2, 7, 1, 3, 6, 5] = out205 :=
  of_decide_eq_true checkedBatch205.1

theorem checked206 : fastSearch 0 10 [0, 4, 2, 1, 7, 6, 3, 5] = out206 :=
  of_decide_eq_true checkedBatch205.2.1

theorem checked207 : fastSearch 0 10 [0, 2, 4, 7, 1, 6, 3, 5] = out207 :=
  of_decide_eq_true checkedBatch205.2.2.1

theorem checked208 : fastSearch 0 10 [4, 2, 0, 7, 1, 6, 3, 5] = out208 :=
  of_decide_eq_true checkedBatch205.2.2.2.1

theorem next209 : fastNext 0 [0, 2, 4, 1, 7, 3, 6, 5] = [[[0], [2, 4], [1, 7], [3], [6], [5]], [[0], [2, 4], [1], [7], [3, 6], [5]], [[0], [2], [4], [1, 7], [3, 6], [5]], [[0, 2, 4], [1, 7], [3, 6], [5]]] :=
  of_decide_eq_true checkedBatch205.2.2.2.2

def out211 : List Schedule := []

def out212 : List Schedule := []

def out213 : List Schedule := []

private theorem checkedBatch210 :
    (decide (fastNext 0 [0, 2, 1, 4, 3, 7, 6, 5] = [[[0], [2], [1, 4], [3, 7], [6], [5]]]) = true) ∧
    (decide (fastSearch 0 12 [2, 0, 1, 4, 3, 7, 6, 5] = out211) = true) ∧
    (decide (fastSearch 0 12 [2, 0, 1, 4, 7, 6, 5, 3] = out212) = true) ∧
    (decide (fastSearch 0 12 [2, 0, 4, 1, 7, 6, 5, 3] = out213) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 4, 3, 5, 6, 7] = [[[0], [2], [1, 4], [3, 5], [6], [7]],
      [[0], [2], [1, 4], [3], [5, 6], [7]],
      [[0], [2], [1], [4], [3, 5, 6], [7]],
      [[0, 2], [1], [4], [3, 5, 6], [7]],
      [[0], [2], [1, 4], [3], [5], [6, 7]],
      [[0], [2], [1], [4], [3, 5], [6, 7]],
      [[0, 2], [1, 4], [3, 5], [6, 7]],
      [[0], [2], [1], [4], [3], [5, 6, 7]],
      [[0, 2], [1], [4], [3], [5, 6, 7]],
      [[0, 2], [1], [4], [3, 5, 6, 7]],
      [[0, 2], [1, 4], [3, 5, 6, 7]]]) = true) := by decide +kernel

theorem next210 : fastNext 0 [0, 2, 1, 4, 3, 7, 6, 5] = [[[0], [2], [1, 4], [3, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch210.1

theorem checked211 : fastSearch 0 12 [2, 0, 1, 4, 3, 7, 6, 5] = out211 :=
  of_decide_eq_true checkedBatch210.2.1

theorem checked212 : fastSearch 0 12 [2, 0, 1, 4, 7, 6, 5, 3] = out212 :=
  of_decide_eq_true checkedBatch210.2.2.1

theorem checked213 : fastSearch 0 12 [2, 0, 4, 1, 7, 6, 5, 3] = out213 :=
  of_decide_eq_true checkedBatch210.2.2.2.1

theorem next214 : fastNext 0 [0, 2, 1, 4, 3, 5, 6, 7] = [[[0], [2], [1, 4], [3, 5], [6], [7]], [[0], [2], [1, 4], [3], [5, 6], [7]], [[0], [2], [1], [4], [3, 5, 6], [7]], [[0, 2], [1], [4], [3, 5, 6], [7]], [[0], [2], [1, 4], [3], [5], [6, 7]], [[0], [2], [1], [4], [3, 5], [6, 7]], [[0, 2], [1, 4], [3, 5], [6, 7]], [[0], [2], [1], [4], [3], [5, 6, 7]], [[0, 2], [1], [4], [3], [5, 6, 7]], [[0, 2], [1], [4], [3, 5, 6, 7]], [[0, 2], [1, 4], [3, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch210.2.2.2.2

def out215 : List Schedule := []

def out216 : List Schedule := []

def out217 : List Schedule := []

def out218 : List Schedule := []

def out219 : List Schedule := []

private theorem checkedBatch215 :
    (decide (fastSearch 0 11 [0, 4, 5, 3, 1, 2, 6, 7] = out215) = true) ∧
    (decide (fastSearch 0 11 [4, 0, 5, 3, 1, 2, 6, 7] = out216) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 3, 1, 5, 6, 2, 7] = out217) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 5, 1, 6, 3, 2, 7] = out218) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 5, 1, 3, 6, 7, 2] = out219) = true) := by decide +kernel

theorem checked215 : fastSearch 0 11 [0, 4, 5, 3, 1, 2, 6, 7] = out215 :=
  of_decide_eq_true checkedBatch215.1

theorem checked216 : fastSearch 0 11 [4, 0, 5, 3, 1, 2, 6, 7] = out216 :=
  of_decide_eq_true checkedBatch215.2.1

theorem checked217 : fastSearch 0 11 [0, 4, 3, 1, 5, 6, 2, 7] = out217 :=
  of_decide_eq_true checkedBatch215.2.2.1

theorem checked218 : fastSearch 0 10 [0, 4, 5, 1, 6, 3, 2, 7] = out218 :=
  of_decide_eq_true checkedBatch215.2.2.2.1

theorem checked219 : fastSearch 0 10 [0, 4, 5, 1, 3, 6, 7, 2] = out219 :=
  of_decide_eq_true checkedBatch215.2.2.2.2

end MarkedDeterminantCoverage0
