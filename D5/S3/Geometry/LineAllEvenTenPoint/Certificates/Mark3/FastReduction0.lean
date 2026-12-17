/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction0
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction0.checked0
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out0 : List Schedule := [[[[2], [4], [1], [3], [5], [0, 6, 7]], [[2, 4], [1, 3, 5, 7], [6], [0]], [[4], [2, 7], [5], [3], [1, 6], [0]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[2], [4], [1], [3, 5], [0, 6, 7]], [[2, 4], [1, 5], [3], [7], [6], [0]], [[4], [2], [5], [1, 3, 7], [6], [0]], [[4], [2, 5, 7], [3], [1], [6], [0]], [[4, 7], [5], [2], [3], [1, 6], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

def out1 : List Schedule := []

def out2 : List Schedule := []

def out3 : List Schedule := [[[[2], [4], [1], [3], [0, 5, 7], [6]], [[2], [4], [1, 3, 7], [5], [0], [6]], [[2], [4], [7], [3], [1, 5], [0, 6]], [[2, 4, 7], [3, 5], [1], [6], [0]], [[7], [4], [2, 5], [3], [1, 6], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

def out4 : List Schedule := [[[[2], [1, 4], [3], [5], [0, 7], [6]], [[2], [4], [1, 3, 5, 7], [0, 6]], [[2, 4, 7], [5], [3], [1], [6], [0]], [[7], [4], [2, 5], [3], [1, 6], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[2], [1, 4], [3], [5], [0, 7], [6]], [[2, 4], [1, 3, 5, 7], [0, 6]], [[4], [2, 7], [5], [3], [1, 6], [0]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

private theorem checkedBatch0 :
    (decide (fastSearch 3 11 [2, 4, 1, 3, 5, 0, 6, 7] = out0) = true) ∧
    (decide (fastSearch 3 11 [2, 4, 1, 3, 0, 6, 5, 7] = out1) = true) ∧
    (decide (fastSearch 3 11 [2, 1, 4, 3, 6, 5, 0, 7] = out2) = true) ∧
    (decide (fastSearch 3 11 [2, 4, 1, 3, 0, 5, 7, 6] = out3) = true) ∧
    (decide (fastSearch 3 11 [2, 1, 4, 3, 5, 0, 7, 6] = out4) = true) := by decide +kernel

theorem checked0 : fastSearch 3 11 [2, 4, 1, 3, 5, 0, 6, 7] = out0 :=
  of_decide_eq_true checkedBatch0.1

theorem checked1 : fastSearch 3 11 [2, 4, 1, 3, 0, 6, 5, 7] = out1 :=
  of_decide_eq_true checkedBatch0.2.1

theorem checked2 : fastSearch 3 11 [2, 1, 4, 3, 6, 5, 0, 7] = out2 :=
  of_decide_eq_true checkedBatch0.2.2.1

theorem checked3 : fastSearch 3 11 [2, 4, 1, 3, 0, 5, 7, 6] = out3 :=
  of_decide_eq_true checkedBatch0.2.2.2.1

theorem checked4 : fastSearch 3 11 [2, 1, 4, 3, 5, 0, 7, 6] = out4 :=
  of_decide_eq_true checkedBatch0.2.2.2.2

def out5 : List Schedule := []

def out7 : List Schedule := [[[[2], [1], [0, 3, 6], [5], [4], [7]], [[2], [1, 6], [3], [0, 5], [4], [7]], [[2], [6], [1], [3], [5], [0, 4, 7]], [[2, 6], [1, 3, 5, 7], [4], [0]], [[6], [2, 7], [5], [3], [1, 4], [0]], [[6, 7], [2, 5], [3], [4], [1], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [1], [0, 3, 6], [5], [4], [7]], [[2], [1, 6], [3], [0, 5], [4], [7]], [[2], [6], [1], [3, 5], [0, 4, 7]], [[2, 6], [1, 5], [3], [7], [4], [0]], [[6], [2], [5], [1, 3, 7], [4], [0]], [[6], [2, 5, 7], [3], [1], [4], [0]], [[6, 7], [5], [2], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [1], [0, 3, 6], [5], [4], [7]], [[2], [1, 6], [3], [0], [5], [4, 7]], [[2], [6], [1], [3], [0, 5, 7], [4]], [[2], [6], [1, 3, 7], [5], [0], [4]], [[2], [6], [7], [3], [1, 5], [0, 4]], [[2, 6, 7], [3, 5], [1], [4], [0]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [1], [0, 3, 6], [5], [4], [7]], [[2], [1], [6], [3], [0, 5], [4, 7]], [[2], [1, 6], [3], [5], [0, 7], [4]], [[2], [6], [1, 3, 5, 7], [0, 4]], [[2, 6, 7], [5], [3], [1], [4], [0]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [1], [0, 3, 6], [5], [4], [7]], [[2], [1], [6], [3], [0, 5], [4, 7]], [[2], [1, 6], [3], [5], [0, 7], [4]], [[2, 6], [1, 3, 5, 7], [0, 4]], [[6], [2, 7], [5], [3], [1, 4], [0]], [[6, 7], [2, 5], [3], [4], [1], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

def out8 : List Schedule := []

def out9 : List Schedule := []

private theorem checkedBatch5 :
    (decide (fastSearch 3 11 [2, 1, 4, 3, 0, 7, 6, 5] = out5) = true) ∧
    (decide (fastNext 3 [2, 1, 4, 3, 0, 5, 6, 7] = [[[2], [1, 4], [3], [0, 5], [6], [7]],
      [[2], [1, 4], [3], [0], [5, 6], [7]],
      [[2], [1], [4], [3], [0, 5, 6], [7]],
      [[2], [1, 4], [3], [0], [5], [6, 7]],
      [[2], [1], [4], [3], [0, 5], [6, 7]],
      [[2], [1], [4], [3], [0], [5, 6, 7]]]) = true) ∧
    (decide (fastSearch 3 12 [2, 1, 0, 3, 6, 5, 4, 7] = out7) = true) ∧
    (decide (fastSearch 3 12 [2, 1, 3, 0, 6, 5, 4, 7] = out8) = true) ∧
    (decide (fastSearch 3 12 [2, 1, 6, 5, 4, 3, 0, 7] = out9) = true) := by decide +kernel

theorem checked5 : fastSearch 3 11 [2, 1, 4, 3, 0, 7, 6, 5] = out5 :=
  of_decide_eq_true checkedBatch5.1

theorem next6 : fastNext 3 [2, 1, 4, 3, 0, 5, 6, 7] = [[[2], [1, 4], [3], [0, 5], [6], [7]], [[2], [1, 4], [3], [0], [5, 6], [7]], [[2], [1], [4], [3], [0, 5, 6], [7]], [[2], [1, 4], [3], [0], [5], [6, 7]], [[2], [1], [4], [3], [0, 5], [6, 7]], [[2], [1], [4], [3], [0], [5, 6, 7]]] :=
  of_decide_eq_true checkedBatch5.2.1

theorem checked7 : fastSearch 3 12 [2, 1, 0, 3, 6, 5, 4, 7] = out7 :=
  of_decide_eq_true checkedBatch5.2.2.1

theorem checked8 : fastSearch 3 12 [2, 1, 3, 0, 6, 5, 4, 7] = out8 :=
  of_decide_eq_true checkedBatch5.2.2.2.1

theorem checked9 : fastSearch 3 12 [2, 1, 6, 5, 4, 3, 0, 7] = out9 :=
  of_decide_eq_true checkedBatch5.2.2.2.2

def out10 : List Schedule := []

def out11 : List Schedule := []

def out12 : List Schedule := []

def out13 : List Schedule := []

def out14 : List Schedule := []

private theorem checkedBatch10 :
    (decide (fastSearch 3 12 [2, 1, 0, 3, 5, 4, 7, 6] = out10) = true) ∧
    (decide (fastSearch 3 12 [2, 1, 5, 4, 3, 0, 7, 6] = out11) = true) ∧
    (decide (fastSearch 3 12 [2, 1, 0, 3, 4, 7, 6, 5] = out12) = true) ∧
    (decide (fastSearch 3 12 [2, 1, 3, 0, 4, 7, 6, 5] = out13) = true) ∧
    (decide (fastSearch 3 12 [2, 1, 0, 4, 3, 7, 6, 5] = out14) = true) := by decide +kernel

theorem checked10 : fastSearch 3 12 [2, 1, 0, 3, 5, 4, 7, 6] = out10 :=
  of_decide_eq_true checkedBatch10.1

theorem checked11 : fastSearch 3 12 [2, 1, 5, 4, 3, 0, 7, 6] = out11 :=
  of_decide_eq_true checkedBatch10.2.1

theorem checked12 : fastSearch 3 12 [2, 1, 0, 3, 4, 7, 6, 5] = out12 :=
  of_decide_eq_true checkedBatch10.2.2.1

theorem checked13 : fastSearch 3 12 [2, 1, 3, 0, 4, 7, 6, 5] = out13 :=
  of_decide_eq_true checkedBatch10.2.2.2.1

theorem checked14 : fastSearch 3 12 [2, 1, 0, 4, 3, 7, 6, 5] = out14 :=
  of_decide_eq_true checkedBatch10.2.2.2.2

def out15 : List Schedule := []

def out16 : List Schedule := []

def out17 : List Schedule := []

def out18 : List Schedule := []

private theorem checkedBatch15 :
    (decide (fastSearch 3 12 [2, 1, 4, 3, 0, 7, 6, 5] = out15) = true) ∧
    (decide (fastSearch 3 12 [2, 1, 3, 0, 7, 6, 5, 4] = out16) = true) ∧
    (decide (fastSearch 3 12 [2, 1, 0, 7, 6, 5, 4, 3] = out17) = true) ∧
    (decide (fastSearch 3 12 [2, 1, 7, 6, 5, 4, 3, 0] = out18) = true) ∧
    (decide (fastNext 3 [2, 1, 0, 3, 4, 5, 6, 7] = [[[2], [1], [0, 3, 4], [5], [6], [7]],
      [[2], [1], [0], [3], [4, 5, 6], [7]],
      [[2], [1], [0, 3], [4, 5, 6], [7]],
      [[2], [1], [0, 3, 4, 5, 6], [7]],
      [[2], [1], [0], [3], [4, 5], [6, 7]],
      [[2], [1], [0, 3, 4, 5], [6, 7]],
      [[2], [1], [0], [3], [4], [5, 6, 7]],
      [[2], [1], [0, 3], [4], [5, 6, 7]],
      [[2], [1], [0], [3, 4], [5, 6, 7]],
      [[2], [1], [0, 3, 4], [5, 6, 7]],
      [[2], [1], [0, 3], [4, 5, 6, 7]],
      [[2], [1], [0], [3, 4, 5, 6, 7]],
      [[2], [1], [0, 3, 4, 5, 6, 7]]]) = true) := by decide +kernel

theorem checked15 : fastSearch 3 12 [2, 1, 4, 3, 0, 7, 6, 5] = out15 :=
  of_decide_eq_true checkedBatch15.1

theorem checked16 : fastSearch 3 12 [2, 1, 3, 0, 7, 6, 5, 4] = out16 :=
  of_decide_eq_true checkedBatch15.2.1

theorem checked17 : fastSearch 3 12 [2, 1, 0, 7, 6, 5, 4, 3] = out17 :=
  of_decide_eq_true checkedBatch15.2.2.1

theorem checked18 : fastSearch 3 12 [2, 1, 7, 6, 5, 4, 3, 0] = out18 :=
  of_decide_eq_true checkedBatch15.2.2.2.1

theorem next19 : fastNext 3 [2, 1, 0, 3, 4, 5, 6, 7] = [[[2], [1], [0, 3, 4], [5], [6], [7]], [[2], [1], [0], [3], [4, 5, 6], [7]], [[2], [1], [0, 3], [4, 5, 6], [7]], [[2], [1], [0, 3, 4, 5, 6], [7]], [[2], [1], [0], [3], [4, 5], [6, 7]], [[2], [1], [0, 3, 4, 5], [6, 7]], [[2], [1], [0], [3], [4], [5, 6, 7]], [[2], [1], [0, 3], [4], [5, 6, 7]], [[2], [1], [0], [3, 4], [5, 6, 7]], [[2], [1], [0, 3, 4], [5, 6, 7]], [[2], [1], [0, 3], [4, 5, 6, 7]], [[2], [1], [0], [3, 4, 5, 6, 7]], [[2], [1], [0, 3, 4, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch15.2.2.2.2

end MarkedDeterminantCoverage3
