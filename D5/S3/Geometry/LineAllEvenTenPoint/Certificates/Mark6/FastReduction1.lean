/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction1
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction1.checked20
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out20 : List Schedule := []

def out21 : List Schedule := []

def out22 : List Schedule := []

def out23 : List Schedule := []

def out24 : List Schedule := []

private theorem checkedBatch20 :
    (decide (fastSearch 6 10 [3, 4, 1, 6, 5, 2, 0, 7] = out20) = true) ∧
    (decide (fastSearch 6 10 [3, 1, 4, 5, 2, 0, 7, 6] = out21) = true) ∧
    (decide (fastSearch 6 10 [3, 1, 4, 0, 2, 7, 6, 5] = out22) = true) ∧
    (decide (fastSearch 6 10 [3, 4, 1, 2, 0, 7, 6, 5] = out23) = true) ∧
    (decide (fastSearch 6 10 [3, 4, 1, 0, 7, 6, 5, 2] = out24) = true) := by decide +kernel

theorem checked20 : fastSearch 6 10 [3, 4, 1, 6, 5, 2, 0, 7] = out20 :=
  of_decide_eq_true checkedBatch20.1

theorem checked21 : fastSearch 6 10 [3, 1, 4, 5, 2, 0, 7, 6] = out21 :=
  of_decide_eq_true checkedBatch20.2.1

theorem checked22 : fastSearch 6 10 [3, 1, 4, 0, 2, 7, 6, 5] = out22 :=
  of_decide_eq_true checkedBatch20.2.2.1

theorem checked23 : fastSearch 6 10 [3, 4, 1, 2, 0, 7, 6, 5] = out23 :=
  of_decide_eq_true checkedBatch20.2.2.2.1

theorem checked24 : fastSearch 6 10 [3, 4, 1, 0, 7, 6, 5, 2] = out24 :=
  of_decide_eq_true checkedBatch20.2.2.2.2

def out25 : List Schedule := []

def out26 : List Schedule := []

def out28 : List Schedule := []

def out29 : List Schedule := []

private theorem checkedBatch25 :
    (decide (fastSearch 6 10 [3, 1, 4, 7, 6, 5, 2, 0] = out25) = true) ∧
    (decide (fastSearch 6 10 [3, 4, 1, 7, 6, 5, 2, 0] = out26) = true) ∧
    (decide (fastNext 6 [3, 1, 4, 0, 2, 5, 6, 7] = [[[3], [1, 4], [0, 2], [5], [6], [7]],
      [[3], [1, 4], [0], [2, 5], [6], [7]],
      [[3], [1], [4], [0, 2, 5], [6], [7]],
      [[3], [1, 4], [0, 2, 5, 6], [7]],
      [[3], [1], [4], [0, 2, 5], [6, 7]],
      [[3], [1], [4], [0], [2], [5, 6, 7]],
      [[3], [1, 4], [0, 2], [5, 6, 7]],
      [[3], [1, 4], [0], [2, 5, 6, 7]],
      [[3], [1], [4], [0, 2, 5, 6, 7]],
      [[3], [1, 4], [0, 2, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 6 11 [3, 1, 0, 4, 5, 2, 6, 7] = out28) = true) ∧
    (decide (fastSearch 6 10 [4, 3, 1, 0, 5, 2, 6, 7] = out29) = true) := by decide +kernel

theorem checked25 : fastSearch 6 10 [3, 1, 4, 7, 6, 5, 2, 0] = out25 :=
  of_decide_eq_true checkedBatch25.1

theorem checked26 : fastSearch 6 10 [3, 4, 1, 7, 6, 5, 2, 0] = out26 :=
  of_decide_eq_true checkedBatch25.2.1

theorem next27 : fastNext 6 [3, 1, 4, 0, 2, 5, 6, 7] = [[[3], [1, 4], [0, 2], [5], [6], [7]], [[3], [1, 4], [0], [2, 5], [6], [7]], [[3], [1], [4], [0, 2, 5], [6], [7]], [[3], [1, 4], [0, 2, 5, 6], [7]], [[3], [1], [4], [0, 2, 5], [6, 7]], [[3], [1], [4], [0], [2], [5, 6, 7]], [[3], [1, 4], [0, 2], [5, 6, 7]], [[3], [1, 4], [0], [2, 5, 6, 7]], [[3], [1], [4], [0, 2, 5, 6, 7]], [[3], [1, 4], [0, 2, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch25.2.2.1

theorem checked28 : fastSearch 6 11 [3, 1, 0, 4, 5, 2, 6, 7] = out28 :=
  of_decide_eq_true checkedBatch25.2.2.2.1

theorem checked29 : fastSearch 6 10 [4, 3, 1, 0, 5, 2, 6, 7] = out29 :=
  of_decide_eq_true checkedBatch25.2.2.2.2

def out30 : List Schedule := []

def out31 : List Schedule := []

def out32 : List Schedule := []

def out33 : List Schedule := []

def out34 : List Schedule := []

private theorem checkedBatch30 :
    (decide (fastSearch 6 10 [3, 1, 4, 5, 0, 2, 6, 7] = out30) = true) ∧
    (decide (fastSearch 6 10 [1, 4, 3, 5, 0, 2, 6, 7] = out31) = true) ∧
    (decide (fastSearch 6 10 [4, 3, 1, 0, 5, 6, 2, 7] = out32) = true) ∧
    (decide (fastSearch 6 10 [4, 3, 1, 0, 5, 2, 7, 6] = out33) = true) ∧
    (decide (fastSearch 6 10 [1, 3, 4, 0, 5, 7, 6, 2] = out34) = true) := by decide +kernel

theorem checked30 : fastSearch 6 10 [3, 1, 4, 5, 0, 2, 6, 7] = out30 :=
  of_decide_eq_true checkedBatch30.1

theorem checked31 : fastSearch 6 10 [1, 4, 3, 5, 0, 2, 6, 7] = out31 :=
  of_decide_eq_true checkedBatch30.2.1

theorem checked32 : fastSearch 6 10 [4, 3, 1, 0, 5, 6, 2, 7] = out32 :=
  of_decide_eq_true checkedBatch30.2.2.1

theorem checked33 : fastSearch 6 10 [4, 3, 1, 0, 5, 2, 7, 6] = out33 :=
  of_decide_eq_true checkedBatch30.2.2.2.1

theorem checked34 : fastSearch 6 10 [1, 3, 4, 0, 5, 7, 6, 2] = out34 :=
  of_decide_eq_true checkedBatch30.2.2.2.2

def out35 : List Schedule := []

def out36 : List Schedule := []

def out37 : List Schedule := []

def out38 : List Schedule := []

private theorem checkedBatch35 :
    (decide (fastSearch 6 10 [4, 3, 1, 0, 5, 7, 6, 2] = out35) = true) ∧
    (decide (fastSearch 6 10 [3, 1, 4, 5, 0, 7, 6, 2] = out36) = true) ∧
    (decide (fastSearch 6 10 [1, 4, 3, 5, 0, 7, 6, 2] = out37) = true) ∧
    (decide (fastSearch 6 10 [4, 3, 1, 5, 0, 7, 6, 2] = out38) = true) ∧
    (decide (fastNext 6 [1, 3, 4, 0, 5, 2, 6, 7] = [[[1, 3, 4], [0], [5], [2], [6], [7]],
      [[1, 3], [4], [0, 5], [2], [6], [7]],
      [[1], [3, 4], [0, 5], [2], [6], [7]],
      [[1, 3, 4], [0], [5], [2, 6], [7]],
      [[1, 3, 4], [0], [5], [2], [6, 7]],
      [[1], [3], [4], [0], [5], [2, 6, 7]],
      [[1, 3, 4], [0], [5], [2, 6, 7]],
      [[1, 3], [4], [0, 5], [2, 6, 7]],
      [[1], [3, 4], [0, 5], [2, 6, 7]],
      [[1, 3, 4], [0, 5], [2, 6, 7]]]) = true) := by decide +kernel

theorem checked35 : fastSearch 6 10 [4, 3, 1, 0, 5, 7, 6, 2] = out35 :=
  of_decide_eq_true checkedBatch35.1

theorem checked36 : fastSearch 6 10 [3, 1, 4, 5, 0, 7, 6, 2] = out36 :=
  of_decide_eq_true checkedBatch35.2.1

theorem checked37 : fastSearch 6 10 [1, 4, 3, 5, 0, 7, 6, 2] = out37 :=
  of_decide_eq_true checkedBatch35.2.2.1

theorem checked38 : fastSearch 6 10 [4, 3, 1, 5, 0, 7, 6, 2] = out38 :=
  of_decide_eq_true checkedBatch35.2.2.2.1

theorem next39 : fastNext 6 [1, 3, 4, 0, 5, 2, 6, 7] = [[[1, 3, 4], [0], [5], [2], [6], [7]], [[1, 3], [4], [0, 5], [2], [6], [7]], [[1], [3, 4], [0, 5], [2], [6], [7]], [[1, 3, 4], [0], [5], [2, 6], [7]], [[1, 3, 4], [0], [5], [2], [6, 7]], [[1], [3], [4], [0], [5], [2, 6, 7]], [[1, 3, 4], [0], [5], [2, 6, 7]], [[1, 3], [4], [0, 5], [2, 6, 7]], [[1], [3, 4], [0, 5], [2, 6, 7]], [[1, 3, 4], [0, 5], [2, 6, 7]]] :=
  of_decide_eq_true checkedBatch35.2.2.2.2

end MarkedDeterminantCoverage6
