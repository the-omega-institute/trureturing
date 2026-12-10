/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction0
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction0.checked0
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out0 : List Schedule := []

def out1 : List Schedule := []

def out2 : List Schedule := []

def out3 : List Schedule := []

def out4 : List Schedule := []

private theorem checkedBatch0 :
    (decide (fastSearch 2 11 [3, 4, 2, 0, 1, 5, 6, 7] = out0) = true) ∧
    (decide (fastSearch 2 11 [3, 0, 2, 4, 6, 5, 1, 7] = out1) = true) ∧
    (decide (fastSearch 2 11 [3, 2, 0, 4, 6, 5, 1, 7] = out2) = true) ∧
    (decide (fastSearch 2 11 [3, 0, 4, 2, 6, 5, 1, 7] = out3) = true) ∧
    (decide (fastSearch 2 11 [3, 4, 2, 0, 6, 5, 1, 7] = out4) = true) := by decide +kernel

theorem checked0 : fastSearch 2 11 [3, 4, 2, 0, 1, 5, 6, 7] = out0 :=
  of_decide_eq_true checkedBatch0.1

theorem checked1 : fastSearch 2 11 [3, 0, 2, 4, 6, 5, 1, 7] = out1 :=
  of_decide_eq_true checkedBatch0.2.1

theorem checked2 : fastSearch 2 11 [3, 2, 0, 4, 6, 5, 1, 7] = out2 :=
  of_decide_eq_true checkedBatch0.2.2.1

theorem checked3 : fastSearch 2 11 [3, 0, 4, 2, 6, 5, 1, 7] = out3 :=
  of_decide_eq_true checkedBatch0.2.2.2.1

theorem checked4 : fastSearch 2 11 [3, 4, 2, 0, 6, 5, 1, 7] = out4 :=
  of_decide_eq_true checkedBatch0.2.2.2.2

def out5 : List Schedule := []

def out6 : List Schedule := []

def out7 : List Schedule := []

def out8 : List Schedule := []

def out9 : List Schedule := []

private theorem checkedBatch5 :
    (decide (fastSearch 2 11 [3, 0, 2, 4, 5, 1, 7, 6] = out5) = true) ∧
    (decide (fastSearch 2 11 [3, 4, 2, 0, 5, 1, 7, 6] = out6) = true) ∧
    (decide (fastSearch 2 11 [3, 0, 2, 4, 1, 7, 6, 5] = out7) = true) ∧
    (decide (fastSearch 2 11 [3, 2, 0, 4, 1, 7, 6, 5] = out8) = true) ∧
    (decide (fastSearch 2 11 [3, 0, 4, 2, 1, 7, 6, 5] = out9) = true) := by decide +kernel

theorem checked5 : fastSearch 2 11 [3, 0, 2, 4, 5, 1, 7, 6] = out5 :=
  of_decide_eq_true checkedBatch5.1

theorem checked6 : fastSearch 2 11 [3, 4, 2, 0, 5, 1, 7, 6] = out6 :=
  of_decide_eq_true checkedBatch5.2.1

theorem checked7 : fastSearch 2 11 [3, 0, 2, 4, 1, 7, 6, 5] = out7 :=
  of_decide_eq_true checkedBatch5.2.2.1

theorem checked8 : fastSearch 2 11 [3, 2, 0, 4, 1, 7, 6, 5] = out8 :=
  of_decide_eq_true checkedBatch5.2.2.2.1

theorem checked9 : fastSearch 2 11 [3, 0, 4, 2, 1, 7, 6, 5] = out9 :=
  of_decide_eq_true checkedBatch5.2.2.2.2

def out10 : List Schedule := []

def out11 : List Schedule := []

def out12 : List Schedule := []

def out13 : List Schedule := []

private theorem checkedBatch10 :
    (decide (fastSearch 2 11 [3, 4, 2, 0, 1, 7, 6, 5] = out10) = true) ∧
    (decide (fastSearch 2 11 [3, 2, 0, 4, 7, 6, 5, 1] = out11) = true) ∧
    (decide (fastSearch 2 11 [3, 0, 4, 2, 7, 6, 5, 1] = out12) = true) ∧
    (decide (fastSearch 2 11 [3, 4, 2, 0, 7, 6, 5, 1] = out13) = true) ∧
    (decide (fastNext 2 [3, 0, 2, 4, 1, 5, 6, 7] = [[[3], [0, 2, 4], [1], [5], [6], [7]],
      [[3], [0], [2], [4], [1, 5, 6], [7]],
      [[3], [0, 2], [4], [1, 5, 6], [7]],
      [[3], [0], [2, 4], [1, 5, 6], [7]],
      [[3], [0, 2, 4], [1, 5, 6], [7]],
      [[3], [0], [2], [4], [1, 5], [6, 7]],
      [[3], [0, 2, 4], [1, 5], [6, 7]],
      [[3], [0], [2], [4], [1], [5, 6, 7]],
      [[3], [0, 2], [4], [1], [5, 6, 7]],
      [[3], [0], [2, 4], [1], [5, 6, 7]],
      [[3], [0, 2, 4], [1], [5, 6, 7]],
      [[3], [0, 2], [4], [1, 5, 6, 7]],
      [[3], [0], [2, 4], [1, 5, 6, 7]],
      [[3], [0, 2, 4], [1, 5, 6, 7]]]) = true) := by decide +kernel

theorem checked10 : fastSearch 2 11 [3, 4, 2, 0, 1, 7, 6, 5] = out10 :=
  of_decide_eq_true checkedBatch10.1

theorem checked11 : fastSearch 2 11 [3, 2, 0, 4, 7, 6, 5, 1] = out11 :=
  of_decide_eq_true checkedBatch10.2.1

theorem checked12 : fastSearch 2 11 [3, 0, 4, 2, 7, 6, 5, 1] = out12 :=
  of_decide_eq_true checkedBatch10.2.2.1

theorem checked13 : fastSearch 2 11 [3, 4, 2, 0, 7, 6, 5, 1] = out13 :=
  of_decide_eq_true checkedBatch10.2.2.2.1

theorem next14 : fastNext 2 [3, 0, 2, 4, 1, 5, 6, 7] = [[[3], [0, 2, 4], [1], [5], [6], [7]], [[3], [0], [2], [4], [1, 5, 6], [7]], [[3], [0, 2], [4], [1, 5, 6], [7]], [[3], [0], [2, 4], [1, 5, 6], [7]], [[3], [0, 2, 4], [1, 5, 6], [7]], [[3], [0], [2], [4], [1, 5], [6, 7]], [[3], [0, 2, 4], [1, 5], [6, 7]], [[3], [0], [2], [4], [1], [5, 6, 7]], [[3], [0, 2], [4], [1], [5, 6, 7]], [[3], [0], [2, 4], [1], [5, 6, 7]], [[3], [0, 2, 4], [1], [5, 6, 7]], [[3], [0, 2], [4], [1, 5, 6, 7]], [[3], [0], [2, 4], [1, 5, 6, 7]], [[3], [0, 2, 4], [1, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch10.2.2.2.2

def out15 : List Schedule := [[[[3], [0], [2], [5], [1, 6], [4, 7]], [[3], [0, 2, 5, 6], [1, 7], [4]], [[3, 6], [5], [2], [0, 7], [1], [4]], [[6], [3], [5], [2, 7], [0, 1, 4]], [[6], [3, 5, 7], [2, 4], [1], [0]], [[6, 7], [5], [3, 4], [2], [1], [0]]]]

def out16 : List Schedule := []

def out17 : List Schedule := []

def out18 : List Schedule := []

private theorem checkedBatch15 :
    (decide (fastSearch 2 11 [3, 0, 2, 5, 1, 6, 4, 7] = out15) = true) ∧
    (decide (fastSearch 2 11 [3, 0, 2, 5, 1, 4, 7, 6] = out16) = true) ∧
    (decide (fastSearch 2 11 [3, 0, 2, 1, 5, 7, 6, 4] = out17) = true) ∧
    (decide (fastSearch 2 11 [3, 2, 0, 1, 5, 7, 6, 4] = out18) = true) ∧
    (decide (fastNext 2 [3, 0, 2, 1, 5, 4, 6, 7] = [[[3], [0], [2], [1, 5], [4, 6], [7]],
      [[3], [0], [2], [1, 5], [4], [6, 7]],
      [[3], [0], [2], [1], [5], [4, 6, 7]],
      [[3], [0, 2], [1], [5], [4, 6, 7]]]) = true) := by decide +kernel

theorem checked15 : fastSearch 2 11 [3, 0, 2, 5, 1, 6, 4, 7] = out15 :=
  of_decide_eq_true checkedBatch15.1

theorem checked16 : fastSearch 2 11 [3, 0, 2, 5, 1, 4, 7, 6] = out16 :=
  of_decide_eq_true checkedBatch15.2.1

theorem checked17 : fastSearch 2 11 [3, 0, 2, 1, 5, 7, 6, 4] = out17 :=
  of_decide_eq_true checkedBatch15.2.2.1

theorem checked18 : fastSearch 2 11 [3, 2, 0, 1, 5, 7, 6, 4] = out18 :=
  of_decide_eq_true checkedBatch15.2.2.2.1

theorem next19 : fastNext 2 [3, 0, 2, 1, 5, 4, 6, 7] = [[[3], [0], [2], [1, 5], [4, 6], [7]], [[3], [0], [2], [1, 5], [4], [6, 7]], [[3], [0], [2], [1], [5], [4, 6, 7]], [[3], [0, 2], [1], [5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch15.2.2.2.2

end MarkedDeterminantCoverage2
