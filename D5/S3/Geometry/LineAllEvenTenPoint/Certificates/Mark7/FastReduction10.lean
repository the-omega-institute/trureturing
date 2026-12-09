/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction10
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction10.next200
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out201 : List Schedule := []

def out202 : List Schedule := []

def out203 : List Schedule := []

def out204 : List Schedule := []

private theorem checkedBatch200 :
    (decide (fastNext 7 [1, 3, 0, 4, 6, 2, 5, 7] = [[[1, 3], [0, 4], [6], [2], [5], [7]],
      [[1, 3], [0], [4, 6], [2], [5], [7]],
      [[1], [3], [0, 4, 6], [2], [5], [7]],
      [[1, 3], [0], [4], [6], [2, 5], [7]],
      [[1], [3], [0, 4], [6], [2, 5], [7]],
      [[1], [3], [0], [4, 6], [2, 5], [7]],
      [[1, 3], [0, 4, 6], [2, 5], [7]],
      [[1], [3], [0, 4, 6], [2], [5, 7]],
      [[1, 3], [0, 4], [6], [2, 5, 7]],
      [[1, 3], [0], [4, 6], [2, 5, 7]],
      [[1], [3], [0, 4, 6], [2, 5, 7]],
      [[1, 3], [0, 4, 6], [2, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 0, 6, 3, 2, 5, 7] = out201) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 0, 3, 6, 5, 2, 7] = out202) = true) ∧
    (decide (fastSearch 7 10 [1, 0, 4, 6, 3, 5, 2, 7] = out203) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 0, 6, 3, 7, 5, 2] = out204) = true) := by decide +kernel

theorem next200 : fastNext 7 [1, 3, 0, 4, 6, 2, 5, 7] = [[[1, 3], [0, 4], [6], [2], [5], [7]], [[1, 3], [0], [4, 6], [2], [5], [7]], [[1], [3], [0, 4, 6], [2], [5], [7]], [[1, 3], [0], [4], [6], [2, 5], [7]], [[1], [3], [0, 4], [6], [2, 5], [7]], [[1], [3], [0], [4, 6], [2, 5], [7]], [[1, 3], [0, 4, 6], [2, 5], [7]], [[1], [3], [0, 4, 6], [2], [5, 7]], [[1, 3], [0, 4], [6], [2, 5, 7]], [[1, 3], [0], [4, 6], [2, 5, 7]], [[1], [3], [0, 4, 6], [2, 5, 7]], [[1, 3], [0, 4, 6], [2, 5, 7]]] :=
  of_decide_eq_true checkedBatch200.1

theorem checked201 : fastSearch 7 10 [1, 4, 0, 6, 3, 2, 5, 7] = out201 :=
  of_decide_eq_true checkedBatch200.2.1

theorem checked202 : fastSearch 7 10 [1, 4, 0, 3, 6, 5, 2, 7] = out202 :=
  of_decide_eq_true checkedBatch200.2.2.1

theorem checked203 : fastSearch 7 10 [1, 0, 4, 6, 3, 5, 2, 7] = out203 :=
  of_decide_eq_true checkedBatch200.2.2.2.1

theorem checked204 : fastSearch 7 10 [1, 4, 0, 6, 3, 7, 5, 2] = out204 :=
  of_decide_eq_true checkedBatch200.2.2.2.2

def out206 : List Schedule := []

def out208 : List Schedule := []

def out209 : List Schedule := []

private theorem checkedBatch205 :
    (decide (fastNext 7 [1, 0, 4, 3, 6, 2, 5, 7] = [[[1], [0, 4], [3, 6], [2], [5], [7]],
      [[1], [0, 4], [3], [6], [2, 5], [7]],
      [[1], [0], [4], [3, 6], [2, 5], [7]],
      [[1], [0, 4], [3, 6], [2, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [1, 4, 3, 0, 2, 6, 7, 5] = out206) = true) ∧
    (decide (fastNext 7 [1, 0, 3, 4, 2, 6, 5, 7] = [[[1], [0, 3, 4], [2], [6], [5], [7]],
      [[1], [0, 3], [4], [2, 6], [5], [7]],
      [[1], [0], [3, 4], [2, 6], [5], [7]],
      [[1], [0, 3, 4], [2], [6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 6, 0, 2, 5, 4, 7] = out208) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 0, 6, 5, 2, 4, 7] = out209) = true) := by decide +kernel

theorem next205 : fastNext 7 [1, 0, 4, 3, 6, 2, 5, 7] = [[[1], [0, 4], [3, 6], [2], [5], [7]], [[1], [0, 4], [3], [6], [2, 5], [7]], [[1], [0], [4], [3, 6], [2, 5], [7]], [[1], [0, 4], [3, 6], [2, 5, 7]]] :=
  of_decide_eq_true checkedBatch205.1

theorem checked206 : fastSearch 7 11 [1, 4, 3, 0, 2, 6, 7, 5] = out206 :=
  of_decide_eq_true checkedBatch205.2.1

theorem next207 : fastNext 7 [1, 0, 3, 4, 2, 6, 5, 7] = [[[1], [0, 3, 4], [2], [6], [5], [7]], [[1], [0, 3], [4], [2, 6], [5], [7]], [[1], [0], [3, 4], [2, 6], [5], [7]], [[1], [0, 3, 4], [2], [6], [5, 7]]] :=
  of_decide_eq_true checkedBatch205.2.2.1

theorem checked208 : fastSearch 7 10 [3, 1, 6, 0, 2, 5, 4, 7] = out208 :=
  of_decide_eq_true checkedBatch205.2.2.2.1

theorem checked209 : fastSearch 7 10 [3, 1, 0, 6, 5, 2, 4, 7] = out209 :=
  of_decide_eq_true checkedBatch205.2.2.2.2

def out210 : List Schedule := []

def out211 : List Schedule := []

def out214 : List Schedule := []

private theorem checkedBatch210 :
    (decide (fastSearch 7 10 [1, 3, 6, 0, 5, 2, 4, 7] = out210) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 6, 0, 5, 2, 7, 4] = out211) = true) ∧
    (decide (fastNext 7 [1, 3, 0, 6, 2, 5, 4, 7] = [[[1, 3], [0, 6], [2], [5], [4], [7]],
      [[1, 3], [0], [6], [2, 5], [4], [7]],
      [[1], [3], [0, 6], [2, 5], [4], [7]],
      [[1, 3], [0, 6], [2, 5], [4, 7]]]) = true) ∧
    (decide (fastNext 7 [1, 0, 3, 2, 6, 5, 4, 7] = [[[1], [0, 3], [2, 6], [5], [4], [7]]]) = true) ∧
    (decide (fastSearch 7 12 [1, 0, 3, 5, 4, 2, 7, 6] = out214) = true) := by decide +kernel

theorem checked210 : fastSearch 7 10 [1, 3, 6, 0, 5, 2, 4, 7] = out210 :=
  of_decide_eq_true checkedBatch210.1

theorem checked211 : fastSearch 7 10 [3, 1, 6, 0, 5, 2, 7, 4] = out211 :=
  of_decide_eq_true checkedBatch210.2.1

theorem next212 : fastNext 7 [1, 3, 0, 6, 2, 5, 4, 7] = [[[1, 3], [0, 6], [2], [5], [4], [7]], [[1, 3], [0], [6], [2, 5], [4], [7]], [[1], [3], [0, 6], [2, 5], [4], [7]], [[1, 3], [0, 6], [2, 5], [4, 7]]] :=
  of_decide_eq_true checkedBatch210.2.2.1

theorem next213 : fastNext 7 [1, 0, 3, 2, 6, 5, 4, 7] = [[[1], [0, 3], [2, 6], [5], [4], [7]]] :=
  of_decide_eq_true checkedBatch210.2.2.2.1

theorem checked214 : fastSearch 7 12 [1, 0, 3, 5, 4, 2, 7, 6] = out214 :=
  of_decide_eq_true checkedBatch210.2.2.2.2

def out215 : List Schedule := []

def out216 : List Schedule := []

def out217 : List Schedule := []

def out218 : List Schedule := []

private theorem checkedBatch215 :
    (decide (fastSearch 7 12 [1, 3, 0, 4, 2, 7, 6, 5] = out215) = true) ∧
    (decide (fastSearch 7 12 [1, 3, 0, 2, 7, 6, 5, 4] = out216) = true) ∧
    (decide (fastSearch 7 12 [1, 0, 3, 7, 6, 5, 4, 2] = out217) = true) ∧
    (decide (fastSearch 7 12 [1, 3, 0, 7, 6, 5, 4, 2] = out218) = true) ∧
    (decide (fastNext 7 [1, 0, 3, 2, 4, 5, 6, 7] = [[[1], [0, 3], [2, 4], [5], [6], [7]],
      [[1], [0, 3], [2], [4, 5], [6], [7]],
      [[1], [0], [3], [2, 4, 5], [6], [7]],
      [[1], [0, 3], [2], [4], [5, 6], [7]],
      [[1], [0], [3], [2, 4], [5, 6], [7]],
      [[1], [0], [3], [2], [4, 5, 6], [7]],
      [[1], [0], [3], [2, 4, 5], [6, 7]],
      [[1], [0, 3], [2, 4], [5, 6, 7]],
      [[1], [0, 3], [2], [4, 5, 6, 7]],
      [[1], [0], [3], [2, 4, 5, 6, 7]],
      [[1], [0, 3], [2, 4, 5, 6, 7]]]) = true) := by decide +kernel

theorem checked215 : fastSearch 7 12 [1, 3, 0, 4, 2, 7, 6, 5] = out215 :=
  of_decide_eq_true checkedBatch215.1

theorem checked216 : fastSearch 7 12 [1, 3, 0, 2, 7, 6, 5, 4] = out216 :=
  of_decide_eq_true checkedBatch215.2.1

theorem checked217 : fastSearch 7 12 [1, 0, 3, 7, 6, 5, 4, 2] = out217 :=
  of_decide_eq_true checkedBatch215.2.2.1

theorem checked218 : fastSearch 7 12 [1, 3, 0, 7, 6, 5, 4, 2] = out218 :=
  of_decide_eq_true checkedBatch215.2.2.2.1

theorem next219 : fastNext 7 [1, 0, 3, 2, 4, 5, 6, 7] = [[[1], [0, 3], [2, 4], [5], [6], [7]], [[1], [0, 3], [2], [4, 5], [6], [7]], [[1], [0], [3], [2, 4, 5], [6], [7]], [[1], [0, 3], [2], [4], [5, 6], [7]], [[1], [0], [3], [2, 4], [5, 6], [7]], [[1], [0], [3], [2], [4, 5, 6], [7]], [[1], [0], [3], [2, 4, 5], [6, 7]], [[1], [0, 3], [2, 4], [5, 6, 7]], [[1], [0, 3], [2], [4, 5, 6, 7]], [[1], [0], [3], [2, 4, 5, 6, 7]], [[1], [0, 3], [2, 4, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch215.2.2.2.2

end MarkedDeterminantCoverage7
