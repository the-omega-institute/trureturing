/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction7
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction7.checked140
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out140 : List Schedule := []

def out141 : List Schedule := []

def out142 : List Schedule := []

def out143 : List Schedule := []

private theorem checkedBatch140 :
    (decide (fastSearch 5 11 [4, 1, 2, 3, 0, 7, 6, 5] = out140) = true) ∧
    (decide (fastSearch 5 11 [4, 1, 2, 0, 7, 6, 5, 3] = out141) = true) ∧
    (decide (fastSearch 5 11 [1, 4, 2, 7, 6, 5, 3, 0] = out142) = true) ∧
    (decide (fastSearch 5 11 [4, 1, 2, 7, 6, 5, 3, 0] = out143) = true) ∧
    (decide (fastNext 5 [1, 4, 2, 0, 3, 5, 6, 7] = [[[1, 4], [2], [0, 3], [5], [6], [7]],
      [[1], [4], [2], [0], [3, 5, 6], [7]],
      [[1, 4], [2], [0, 3, 5, 6], [7]],
      [[1, 4], [2], [0], [3], [5], [6, 7]],
      [[1], [4], [2], [0, 3], [5], [6, 7]],
      [[1, 4], [2], [0, 3, 5], [6, 7]],
      [[1, 4], [2], [0, 3], [5, 6, 7]],
      [[1, 4], [2], [0], [3, 5, 6, 7]],
      [[1], [4], [2], [0, 3, 5, 6, 7]],
      [[1, 4], [2], [0, 3, 5, 6, 7]]]) = true) := by decide +kernel

theorem checked140 : fastSearch 5 11 [4, 1, 2, 3, 0, 7, 6, 5] = out140 :=
  of_decide_eq_true checkedBatch140.1

theorem checked141 : fastSearch 5 11 [4, 1, 2, 0, 7, 6, 5, 3] = out141 :=
  of_decide_eq_true checkedBatch140.2.1

theorem checked142 : fastSearch 5 11 [1, 4, 2, 7, 6, 5, 3, 0] = out142 :=
  of_decide_eq_true checkedBatch140.2.2.1

theorem checked143 : fastSearch 5 11 [4, 1, 2, 7, 6, 5, 3, 0] = out143 :=
  of_decide_eq_true checkedBatch140.2.2.2.1

theorem next144 : fastNext 5 [1, 4, 2, 0, 3, 5, 6, 7] = [[[1, 4], [2], [0, 3], [5], [6], [7]], [[1], [4], [2], [0], [3, 5, 6], [7]], [[1, 4], [2], [0, 3, 5, 6], [7]], [[1, 4], [2], [0], [3], [5], [6, 7]], [[1], [4], [2], [0, 3], [5], [6, 7]], [[1, 4], [2], [0, 3, 5], [6, 7]], [[1, 4], [2], [0, 3], [5, 6, 7]], [[1, 4], [2], [0], [3, 5, 6, 7]], [[1], [4], [2], [0, 3, 5, 6, 7]], [[1, 4], [2], [0, 3, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch140.2.2.2.2

def out145 : List Schedule := [[[[4], [1], [2], [0, 5, 6], [3], [7]], [[4], [1], [2, 6], [5], [0], [3, 7]], [[4], [1, 6], [2], [5], [0, 7], [3]], [[4], [6], [1], [2, 5, 7], [0], [3]], [[4], [6], [1, 7], [5], [2], [0, 3]], [[4, 6, 7], [1, 5], [2], [3], [0]], [[7], [6], [4, 5], [1, 2, 3], [0]]]]

def out146 : List Schedule := []

def out147 : List Schedule := []

def out148 : List Schedule := [[[[1, 4], [2], [5], [0, 7], [6], [3]], [[4], [1], [2, 5, 7], [0], [6], [3]], [[4], [1, 7], [5], [2], [0, 6], [3]], [[4, 7], [1], [5], [2, 6], [0], [3]], [[7], [4], [1, 5, 6], [2], [0], [3]], [[7], [4, 6], [5], [1], [2], [0, 3]], [[7], [6], [4, 5], [1, 2, 3], [0]]], [[[1, 4], [2], [5], [0, 7], [6], [3]], [[4], [1, 2, 5, 7], [0, 6], [3]], [[4], [7], [5], [2], [1, 6], [0, 3]], [[4], [7], [5], [2, 6], [1, 3], [0]], [[4, 7], [5], [6], [2, 3], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

private theorem checkedBatch145 :
    (decide (fastSearch 5 11 [4, 1, 2, 0, 5, 6, 3, 7] = out145) = true) ∧
    (decide (fastSearch 5 11 [4, 1, 2, 0, 5, 3, 7, 6] = out146) = true) ∧
    (decide (fastSearch 5 11 [1, 4, 2, 0, 5, 7, 6, 3] = out147) = true) ∧
    (decide (fastSearch 5 11 [1, 4, 2, 5, 0, 7, 6, 3] = out148) = true) ∧
    (decide (fastNext 5 [1, 4, 2, 0, 5, 3, 6, 7] = [[[1, 4], [2], [0], [5], [3, 6], [7]],
      [[1, 4], [2], [0], [5], [3], [6, 7]],
      [[1], [4], [2], [0], [5], [3, 6, 7]],
      [[1], [4], [2], [0, 5], [3, 6, 7]]]) = true) := by decide +kernel

theorem checked145 : fastSearch 5 11 [4, 1, 2, 0, 5, 6, 3, 7] = out145 :=
  of_decide_eq_true checkedBatch145.1

theorem checked146 : fastSearch 5 11 [4, 1, 2, 0, 5, 3, 7, 6] = out146 :=
  of_decide_eq_true checkedBatch145.2.1

theorem checked147 : fastSearch 5 11 [1, 4, 2, 0, 5, 7, 6, 3] = out147 :=
  of_decide_eq_true checkedBatch145.2.2.1

theorem checked148 : fastSearch 5 11 [1, 4, 2, 5, 0, 7, 6, 3] = out148 :=
  of_decide_eq_true checkedBatch145.2.2.2.1

theorem next149 : fastNext 5 [1, 4, 2, 0, 5, 3, 6, 7] = [[[1, 4], [2], [0], [5], [3, 6], [7]], [[1, 4], [2], [0], [5], [3], [6, 7]], [[1], [4], [2], [0], [5], [3, 6, 7]], [[1], [4], [2], [0, 5], [3, 6, 7]]] :=
  of_decide_eq_true checkedBatch145.2.2.2.2

def out150 : List Schedule := []

def out151 : List Schedule := []

def out152 : List Schedule := []

def out153 : List Schedule := []

private theorem checkedBatch150 :
    (decide (fastSearch 5 11 [4, 1, 2, 3, 0, 6, 5, 7] = out150) = true) ∧
    (decide (fastSearch 5 11 [4, 1, 2, 0, 6, 3, 5, 7] = out151) = true) ∧
    (decide (fastSearch 5 11 [1, 4, 2, 6, 3, 0, 5, 7] = out152) = true) ∧
    (decide (fastSearch 5 11 [1, 4, 2, 6, 3, 0, 7, 5] = out153) = true) ∧
    (decide (fastNext 5 [1, 4, 2, 0, 3, 6, 5, 7] = [[[1, 4], [2], [0, 3], [6], [5], [7]],
      [[1, 4], [2], [0], [3, 6], [5], [7]],
      [[1], [4], [2], [0, 3, 6], [5], [7]],
      [[1], [4], [2], [0, 3, 6], [5, 7]]]) = true) := by decide +kernel

theorem checked150 : fastSearch 5 11 [4, 1, 2, 3, 0, 6, 5, 7] = out150 :=
  of_decide_eq_true checkedBatch150.1

theorem checked151 : fastSearch 5 11 [4, 1, 2, 0, 6, 3, 5, 7] = out151 :=
  of_decide_eq_true checkedBatch150.2.1

theorem checked152 : fastSearch 5 11 [1, 4, 2, 6, 3, 0, 5, 7] = out152 :=
  of_decide_eq_true checkedBatch150.2.2.1

theorem checked153 : fastSearch 5 11 [1, 4, 2, 6, 3, 0, 7, 5] = out153 :=
  of_decide_eq_true checkedBatch150.2.2.2.1

theorem next154 : fastNext 5 [1, 4, 2, 0, 3, 6, 5, 7] = [[[1, 4], [2], [0, 3], [6], [5], [7]], [[1, 4], [2], [0], [3, 6], [5], [7]], [[1], [4], [2], [0, 3, 6], [5], [7]], [[1], [4], [2], [0, 3, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch150.2.2.2.2

def out155 : List Schedule := []

def out156 : List Schedule := []

def out157 : List Schedule := []

def out158 : List Schedule := [[[[1], [0, 4], [2, 6], [5], [7], [3]], [[1, 4], [0, 6], [2], [5], [7], [3]], [[4], [1, 6], [0, 2, 5, 7], [3]], [[4], [6], [1, 7], [5], [2], [0, 3]], [[4, 6, 7], [1, 5], [2], [3], [0]], [[7], [6], [4, 5], [1, 2, 3], [0]]]]

def out159 : List Schedule := []

private theorem checkedBatch155 :
    (decide (fastSearch 5 11 [1, 2, 0, 6, 4, 5, 3, 7] = out155) = true) ∧
    (decide (fastSearch 5 11 [1, 0, 6, 4, 2, 5, 3, 7] = out156) = true) ∧
    (decide (fastSearch 5 11 [1, 2, 0, 4, 6, 5, 7, 3] = out157) = true) ∧
    (decide (fastSearch 5 11 [1, 0, 4, 2, 6, 5, 7, 3] = out158) = true) ∧
    (decide (fastSearch 5 11 [1, 0, 2, 6, 4, 5, 7, 3] = out159) = true) := by decide +kernel

theorem checked155 : fastSearch 5 11 [1, 2, 0, 6, 4, 5, 3, 7] = out155 :=
  of_decide_eq_true checkedBatch155.1

theorem checked156 : fastSearch 5 11 [1, 0, 6, 4, 2, 5, 3, 7] = out156 :=
  of_decide_eq_true checkedBatch155.2.1

theorem checked157 : fastSearch 5 11 [1, 2, 0, 4, 6, 5, 7, 3] = out157 :=
  of_decide_eq_true checkedBatch155.2.2.1

theorem checked158 : fastSearch 5 11 [1, 0, 4, 2, 6, 5, 7, 3] = out158 :=
  of_decide_eq_true checkedBatch155.2.2.2.1

theorem checked159 : fastSearch 5 11 [1, 0, 2, 6, 4, 5, 7, 3] = out159 :=
  of_decide_eq_true checkedBatch155.2.2.2.2

end MarkedDeterminantCoverage5
