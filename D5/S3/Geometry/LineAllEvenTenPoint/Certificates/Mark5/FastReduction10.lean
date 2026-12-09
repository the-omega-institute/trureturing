/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction10
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction10.checked200
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out200 : List Schedule := []

def out201 : List Schedule := []

def out203 : List Schedule := [[[[2], [4], [0, 6], [5], [3], [1, 7]], [[2, 4, 6], [0, 5], [3], [7], [1]], [[6], [4], [2, 5], [0, 3, 7], [1]], [[6], [4], [5], [2, 7], [3], [0, 1]], [[6], [4, 5, 7], [2], [3], [1], [0]], [[6, 7], [5], [4], [2, 3], [1], [0]]]]

def out204 : List Schedule := []

private theorem checkedBatch200 :
    (decide (fastSearch 5 10 [2, 4, 0, 1, 6, 5, 7, 3] = out200) = true) ∧
    (decide (fastSearch 5 10 [2, 0, 4, 6, 1, 5, 7, 3] = out201) = true) ∧
    (decide (fastNext 5 [2, 0, 4, 1, 6, 5, 3, 7] = [[[2], [0, 4], [1, 6], [5], [3], [7]],
      [[2], [0, 4], [1], [6], [5], [3, 7]],
      [[2], [0], [4], [1, 6], [5], [3, 7]]]) = true) ∧
    (decide (fastSearch 5 11 [2, 4, 0, 6, 5, 3, 1, 7] = out203) = true) ∧
    (decide (fastSearch 5 11 [2, 4, 0, 1, 3, 5, 7, 6] = out204) = true) := by decide +kernel

theorem checked200 : fastSearch 5 10 [2, 4, 0, 1, 6, 5, 7, 3] = out200 :=
  of_decide_eq_true checkedBatch200.1

theorem checked201 : fastSearch 5 10 [2, 0, 4, 6, 1, 5, 7, 3] = out201 :=
  of_decide_eq_true checkedBatch200.2.1

theorem next202 : fastNext 5 [2, 0, 4, 1, 6, 5, 3, 7] = [[[2], [0, 4], [1, 6], [5], [3], [7]], [[2], [0, 4], [1], [6], [5], [3, 7]], [[2], [0], [4], [1, 6], [5], [3, 7]]] :=
  of_decide_eq_true checkedBatch200.2.2.1

theorem checked203 : fastSearch 5 11 [2, 4, 0, 6, 5, 3, 1, 7] = out203 :=
  of_decide_eq_true checkedBatch200.2.2.2.1

theorem checked204 : fastSearch 5 11 [2, 4, 0, 1, 3, 5, 7, 6] = out204 :=
  of_decide_eq_true checkedBatch200.2.2.2.2

def out205 : List Schedule := []

def out206 : List Schedule := []

def out207 : List Schedule := []

def out208 : List Schedule := []

def out209 : List Schedule := []

private theorem checkedBatch205 :
    (decide (fastSearch 5 11 [2, 0, 4, 3, 1, 5, 7, 6] = out205) = true) ∧
    (decide (fastSearch 5 11 [2, 4, 0, 5, 3, 1, 7, 6] = out206) = true) ∧
    (decide (fastSearch 5 11 [2, 4, 0, 3, 1, 7, 6, 5] = out207) = true) ∧
    (decide (fastSearch 5 11 [2, 4, 0, 1, 7, 6, 5, 3] = out208) = true) ∧
    (decide (fastSearch 5 11 [2, 0, 4, 7, 6, 5, 3, 1] = out209) = true) := by decide +kernel

theorem checked205 : fastSearch 5 11 [2, 0, 4, 3, 1, 5, 7, 6] = out205 :=
  of_decide_eq_true checkedBatch205.1

theorem checked206 : fastSearch 5 11 [2, 4, 0, 5, 3, 1, 7, 6] = out206 :=
  of_decide_eq_true checkedBatch205.2.1

theorem checked207 : fastSearch 5 11 [2, 4, 0, 3, 1, 7, 6, 5] = out207 :=
  of_decide_eq_true checkedBatch205.2.2.1

theorem checked208 : fastSearch 5 11 [2, 4, 0, 1, 7, 6, 5, 3] = out208 :=
  of_decide_eq_true checkedBatch205.2.2.2.1

theorem checked209 : fastSearch 5 11 [2, 0, 4, 7, 6, 5, 3, 1] = out209 :=
  of_decide_eq_true checkedBatch205.2.2.2.2

def out210 : List Schedule := []

def out212 : List Schedule := []

def out213 : List Schedule := []

def out214 : List Schedule := []

private theorem checkedBatch210 :
    (decide (fastSearch 5 11 [2, 4, 0, 7, 6, 5, 3, 1] = out210) = true) ∧
    (decide (fastNext 5 [2, 0, 4, 1, 3, 5, 6, 7] = [[[2], [0, 4], [1, 3], [5], [6], [7]],
      [[2], [0], [4], [1], [3, 5, 6], [7]],
      [[2], [0, 4], [1, 3, 5, 6], [7]],
      [[2], [0, 4], [1], [3], [5], [6, 7]],
      [[2], [0], [4], [1, 3], [5], [6, 7]],
      [[2], [0, 4], [1, 3, 5], [6, 7]],
      [[2], [0, 4], [1, 3], [5, 6, 7]],
      [[2], [0, 4], [1], [3, 5, 6, 7]],
      [[2], [0], [4], [1, 3, 5, 6, 7]],
      [[2], [0, 4], [1, 3, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 5 11 [2, 0, 1, 6, 4, 5, 3, 7] = out212) = true) ∧
    (decide (fastSearch 5 11 [0, 2, 6, 4, 1, 5, 3, 7] = out213) = true) ∧
    (decide (fastSearch 5 11 [2, 0, 1, 4, 6, 5, 7, 3] = out214) = true) := by decide +kernel

theorem checked210 : fastSearch 5 11 [2, 4, 0, 7, 6, 5, 3, 1] = out210 :=
  of_decide_eq_true checkedBatch210.1

theorem next211 : fastNext 5 [2, 0, 4, 1, 3, 5, 6, 7] = [[[2], [0, 4], [1, 3], [5], [6], [7]], [[2], [0], [4], [1], [3, 5, 6], [7]], [[2], [0, 4], [1, 3, 5, 6], [7]], [[2], [0, 4], [1], [3], [5], [6, 7]], [[2], [0], [4], [1, 3], [5], [6, 7]], [[2], [0, 4], [1, 3, 5], [6, 7]], [[2], [0, 4], [1, 3], [5, 6, 7]], [[2], [0, 4], [1], [3, 5, 6, 7]], [[2], [0], [4], [1, 3, 5, 6, 7]], [[2], [0, 4], [1, 3, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch210.2.1

theorem checked212 : fastSearch 5 11 [2, 0, 1, 6, 4, 5, 3, 7] = out212 :=
  of_decide_eq_true checkedBatch210.2.2.1

theorem checked213 : fastSearch 5 11 [0, 2, 6, 4, 1, 5, 3, 7] = out213 :=
  of_decide_eq_true checkedBatch210.2.2.2.1

theorem checked214 : fastSearch 5 11 [2, 0, 1, 4, 6, 5, 7, 3] = out214 :=
  of_decide_eq_true checkedBatch210.2.2.2.2

def out215 : List Schedule := []

def out216 : List Schedule := []

def out217 : List Schedule := []

def out219 : List Schedule := []

private theorem checkedBatch215 :
    (decide (fastSearch 5 11 [0, 2, 4, 1, 6, 5, 7, 3] = out215) = true) ∧
    (decide (fastSearch 5 11 [0, 2, 1, 6, 4, 5, 7, 3] = out216) = true) ∧
    (decide (fastSearch 5 11 [2, 0, 6, 4, 1, 5, 7, 3] = out217) = true) ∧
    (decide (fastNext 5 [0, 2, 1, 4, 6, 5, 3, 7] = [[[0, 2], [1, 4], [6], [5], [3], [7]],
      [[0, 2], [1], [4, 6], [5], [3], [7]],
      [[0], [2], [1, 4, 6], [5], [3], [7]],
      [[0, 2], [1], [4], [6], [5], [3, 7]],
      [[0], [2], [1, 4], [6], [5], [3, 7]],
      [[0], [2], [1], [4, 6], [5], [3, 7]],
      [[0, 2], [1, 4, 6], [5], [3, 7]]]) = true) ∧
    (decide (fastSearch 5 11 [2, 4, 0, 6, 1, 5, 3, 7] = out219) = true) := by decide +kernel

theorem checked215 : fastSearch 5 11 [0, 2, 4, 1, 6, 5, 7, 3] = out215 :=
  of_decide_eq_true checkedBatch215.1

theorem checked216 : fastSearch 5 11 [0, 2, 1, 6, 4, 5, 7, 3] = out216 :=
  of_decide_eq_true checkedBatch215.2.1

theorem checked217 : fastSearch 5 11 [2, 0, 6, 4, 1, 5, 7, 3] = out217 :=
  of_decide_eq_true checkedBatch215.2.2.1

theorem next218 : fastNext 5 [0, 2, 1, 4, 6, 5, 3, 7] = [[[0, 2], [1, 4], [6], [5], [3], [7]], [[0, 2], [1], [4, 6], [5], [3], [7]], [[0], [2], [1, 4, 6], [5], [3], [7]], [[0, 2], [1], [4], [6], [5], [3, 7]], [[0], [2], [1, 4], [6], [5], [3, 7]], [[0], [2], [1], [4, 6], [5], [3, 7]], [[0, 2], [1, 4, 6], [5], [3, 7]]] :=
  of_decide_eq_true checkedBatch215.2.2.2.1

theorem checked219 : fastSearch 5 11 [2, 4, 0, 6, 1, 5, 3, 7] = out219 :=
  of_decide_eq_true checkedBatch215.2.2.2.2

end MarkedDeterminantCoverage5
