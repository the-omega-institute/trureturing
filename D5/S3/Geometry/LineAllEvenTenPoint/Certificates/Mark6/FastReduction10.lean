/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction10
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction10.checked200
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out200 : List Schedule := []

def out201 : List Schedule := []

def out202 : List Schedule := []

def out203 : List Schedule := []

def out204 : List Schedule := []

private theorem checkedBatch200 :
    (decide (fastSearch 6 11 [2, 4, 1, 0, 5, 6, 3, 7] = out200) = true) ∧
    (decide (fastSearch 6 11 [2, 0, 5, 4, 1, 6, 3, 7] = out201) = true) ∧
    (decide (fastSearch 6 11 [2, 5, 4, 1, 0, 6, 3, 7] = out202) = true) ∧
    (decide (fastSearch 6 11 [2, 4, 1, 0, 5, 3, 7, 6] = out203) = true) ∧
    (decide (fastSearch 6 11 [2, 0, 5, 4, 1, 3, 7, 6] = out204) = true) := by decide +kernel

theorem checked200 : fastSearch 6 11 [2, 4, 1, 0, 5, 6, 3, 7] = out200 :=
  of_decide_eq_true checkedBatch200.1

theorem checked201 : fastSearch 6 11 [2, 0, 5, 4, 1, 6, 3, 7] = out201 :=
  of_decide_eq_true checkedBatch200.2.1

theorem checked202 : fastSearch 6 11 [2, 5, 4, 1, 0, 6, 3, 7] = out202 :=
  of_decide_eq_true checkedBatch200.2.2.1

theorem checked203 : fastSearch 6 11 [2, 4, 1, 0, 5, 3, 7, 6] = out203 :=
  of_decide_eq_true checkedBatch200.2.2.2.1

theorem checked204 : fastSearch 6 11 [2, 0, 5, 4, 1, 3, 7, 6] = out204 :=
  of_decide_eq_true checkedBatch200.2.2.2.2

def out205 : List Schedule := []

def out206 : List Schedule := []

def out207 : List Schedule := []

def out208 : List Schedule := []

def out209 : List Schedule := []

private theorem checkedBatch205 :
    (decide (fastSearch 6 11 [2, 5, 4, 1, 0, 3, 7, 6] = out205) = true) ∧
    (decide (fastSearch 6 11 [2, 0, 1, 4, 5, 7, 6, 3] = out206) = true) ∧
    (decide (fastSearch 6 11 [2, 4, 1, 0, 5, 7, 6, 3] = out207) = true) ∧
    (decide (fastSearch 6 11 [2, 0, 5, 4, 1, 7, 6, 3] = out208) = true) ∧
    (decide (fastSearch 6 11 [2, 5, 4, 1, 0, 7, 6, 3] = out209) = true) := by decide +kernel

theorem checked205 : fastSearch 6 11 [2, 5, 4, 1, 0, 3, 7, 6] = out205 :=
  of_decide_eq_true checkedBatch205.1

theorem checked206 : fastSearch 6 11 [2, 0, 1, 4, 5, 7, 6, 3] = out206 :=
  of_decide_eq_true checkedBatch205.2.1

theorem checked207 : fastSearch 6 11 [2, 4, 1, 0, 5, 7, 6, 3] = out207 :=
  of_decide_eq_true checkedBatch205.2.2.1

theorem checked208 : fastSearch 6 11 [2, 0, 5, 4, 1, 7, 6, 3] = out208 :=
  of_decide_eq_true checkedBatch205.2.2.2.1

theorem checked209 : fastSearch 6 11 [2, 5, 4, 1, 0, 7, 6, 3] = out209 :=
  of_decide_eq_true checkedBatch205.2.2.2.2

def out211 : List Schedule := []

def out212 : List Schedule := []

def out213 : List Schedule := []

def out214 : List Schedule := []

private theorem checkedBatch210 :
    (decide (fastNext 6 [2, 0, 1, 4, 5, 3, 6, 7] = [[[2], [0, 1, 4], [5], [3], [6], [7]],
      [[2], [0, 1], [4, 5], [3], [6], [7]],
      [[2], [0], [1, 4, 5], [3], [6], [7]],
      [[2], [0, 1, 4], [5], [3, 6], [7]],
      [[2], [0], [1, 4, 5], [3, 6], [7]],
      [[2], [0, 1, 4, 5], [3, 6], [7]],
      [[2], [0, 1, 4], [5], [3], [6, 7]],
      [[2], [0], [1, 4, 5], [3], [6, 7]],
      [[2], [0, 1, 4, 5], [3], [6, 7]],
      [[2], [0], [1], [4], [5], [3, 6, 7]],
      [[2], [0, 1, 4], [5], [3, 6, 7]],
      [[2], [0, 1], [4, 5], [3, 6, 7]],
      [[2], [0], [1, 4, 5], [3, 6, 7]],
      [[2], [0, 1, 4, 5], [3, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 11 [4, 2, 0, 1, 5, 3, 6, 7] = out211) = true) ∧
    (decide (fastSearch 6 10 [2, 5, 4, 0, 1, 3, 6, 7] = out212) = true) ∧
    (decide (fastSearch 6 10 [2, 4, 0, 5, 3, 1, 6, 7] = out213) = true) ∧
    (decide (fastSearch 6 10 [2, 0, 5, 4, 3, 1, 6, 7] = out214) = true) := by decide +kernel

theorem next210 : fastNext 6 [2, 0, 1, 4, 5, 3, 6, 7] = [[[2], [0, 1, 4], [5], [3], [6], [7]], [[2], [0, 1], [4, 5], [3], [6], [7]], [[2], [0], [1, 4, 5], [3], [6], [7]], [[2], [0, 1, 4], [5], [3, 6], [7]], [[2], [0], [1, 4, 5], [3, 6], [7]], [[2], [0, 1, 4, 5], [3, 6], [7]], [[2], [0, 1, 4], [5], [3], [6, 7]], [[2], [0], [1, 4, 5], [3], [6, 7]], [[2], [0, 1, 4, 5], [3], [6, 7]], [[2], [0], [1], [4], [5], [3, 6, 7]], [[2], [0, 1, 4], [5], [3, 6, 7]], [[2], [0, 1], [4, 5], [3, 6, 7]], [[2], [0], [1, 4, 5], [3, 6, 7]], [[2], [0, 1, 4, 5], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch210.1

theorem checked211 : fastSearch 6 11 [4, 2, 0, 1, 5, 3, 6, 7] = out211 :=
  of_decide_eq_true checkedBatch210.2.1

theorem checked212 : fastSearch 6 10 [2, 5, 4, 0, 1, 3, 6, 7] = out212 :=
  of_decide_eq_true checkedBatch210.2.2.1

theorem checked213 : fastSearch 6 10 [2, 4, 0, 5, 3, 1, 6, 7] = out213 :=
  of_decide_eq_true checkedBatch210.2.2.2.1

theorem checked214 : fastSearch 6 10 [2, 0, 5, 4, 3, 1, 6, 7] = out214 :=
  of_decide_eq_true checkedBatch210.2.2.2.2

def out215 : List Schedule := []

def out216 : List Schedule := []

def out217 : List Schedule := []

def out218 : List Schedule := []

def out219 : List Schedule := []

private theorem checkedBatch215 :
    (decide (fastSearch 6 10 [2, 5, 4, 0, 1, 6, 3, 7] = out215) = true) ∧
    (decide (fastSearch 6 10 [2, 5, 4, 0, 6, 3, 1, 7] = out216) = true) ∧
    (decide (fastSearch 6 10 [2, 5, 4, 0, 1, 3, 7, 6] = out217) = true) ∧
    (decide (fastSearch 6 10 [2, 0, 4, 5, 1, 7, 6, 3] = out218) = true) ∧
    (decide (fastSearch 6 10 [2, 5, 4, 0, 1, 7, 6, 3] = out219) = true) := by decide +kernel

theorem checked215 : fastSearch 6 10 [2, 5, 4, 0, 1, 6, 3, 7] = out215 :=
  of_decide_eq_true checkedBatch215.1

theorem checked216 : fastSearch 6 10 [2, 5, 4, 0, 6, 3, 1, 7] = out216 :=
  of_decide_eq_true checkedBatch215.2.1

theorem checked217 : fastSearch 6 10 [2, 5, 4, 0, 1, 3, 7, 6] = out217 :=
  of_decide_eq_true checkedBatch215.2.2.1

theorem checked218 : fastSearch 6 10 [2, 0, 4, 5, 1, 7, 6, 3] = out218 :=
  of_decide_eq_true checkedBatch215.2.2.2.1

theorem checked219 : fastSearch 6 10 [2, 5, 4, 0, 1, 7, 6, 3] = out219 :=
  of_decide_eq_true checkedBatch215.2.2.2.2

end MarkedDeterminantCoverage6
