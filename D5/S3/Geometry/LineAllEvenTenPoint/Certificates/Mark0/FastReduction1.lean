/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction1
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction1.checked20
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out20 : List Schedule := []

def out21 : List Schedule := []

def out23 : List Schedule := []

def out24 : List Schedule := []

private theorem checkedBatch20 :
    (decide (fastSearch 0 11 [0, 3, 2, 4, 6, 1, 7, 5] = out20) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 4, 2, 6, 1, 7, 5] = out21) = true) ∧
    (decide (fastNext 0 [0, 3, 2, 4, 1, 6, 5, 7] = [[[0], [3], [2, 4], [1, 6], [5], [7]],
      [[0], [3], [2, 4], [1], [6], [5, 7]],
      [[0], [3], [2], [4], [1, 6], [5, 7]],
      [[0, 3], [2, 4], [1, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 0 12 [0, 3, 2, 1, 6, 5, 4, 7] = out23) = true) ∧
    (decide (fastSearch 0 12 [3, 0, 2, 1, 6, 5, 4, 7] = out24) = true) := by decide +kernel

theorem checked20 : fastSearch 0 11 [0, 3, 2, 4, 6, 1, 7, 5] = out20 :=
  of_decide_eq_true checkedBatch20.1

theorem checked21 : fastSearch 0 11 [3, 0, 4, 2, 6, 1, 7, 5] = out21 :=
  of_decide_eq_true checkedBatch20.2.1

theorem next22 : fastNext 0 [0, 3, 2, 4, 1, 6, 5, 7] = [[[0], [3], [2, 4], [1, 6], [5], [7]], [[0], [3], [2, 4], [1], [6], [5, 7]], [[0], [3], [2], [4], [1, 6], [5, 7]], [[0, 3], [2, 4], [1, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch20.2.2.1

theorem checked23 : fastSearch 0 12 [0, 3, 2, 1, 6, 5, 4, 7] = out23 :=
  of_decide_eq_true checkedBatch20.2.2.2.1

theorem checked24 : fastSearch 0 12 [3, 0, 2, 1, 6, 5, 4, 7] = out24 :=
  of_decide_eq_true checkedBatch20.2.2.2.2

def out25 : List Schedule := []

def out26 : List Schedule := []

def out27 : List Schedule := []

def out28 : List Schedule := []

def out29 : List Schedule := []

private theorem checkedBatch25 :
    (decide (fastSearch 0 12 [3, 0, 2, 6, 5, 4, 1, 7] = out25) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 4, 2, 5, 1, 7, 6] = out26) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 4, 2, 1, 7, 5, 6] = out27) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 2, 4, 7, 5, 1, 6] = out28) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 2, 4, 7, 5, 1, 6] = out29) = true) := by decide +kernel

theorem checked25 : fastSearch 0 12 [3, 0, 2, 6, 5, 4, 1, 7] = out25 :=
  of_decide_eq_true checkedBatch25.1

theorem checked26 : fastSearch 0 11 [0, 3, 4, 2, 5, 1, 7, 6] = out26 :=
  of_decide_eq_true checkedBatch25.2.1

theorem checked27 : fastSearch 0 11 [0, 3, 4, 2, 1, 7, 5, 6] = out27 :=
  of_decide_eq_true checkedBatch25.2.2.1

theorem checked28 : fastSearch 0 11 [0, 3, 2, 4, 7, 5, 1, 6] = out28 :=
  of_decide_eq_true checkedBatch25.2.2.2.1

theorem checked29 : fastSearch 0 11 [3, 0, 2, 4, 7, 5, 1, 6] = out29 :=
  of_decide_eq_true checkedBatch25.2.2.2.2

def out31 : List Schedule := []

def out32 : List Schedule := []

def out33 : List Schedule := []

def out34 : List Schedule := []

private theorem checkedBatch30 :
    (decide (fastNext 0 [0, 3, 2, 4, 1, 5, 7, 6] = [[[0], [3], [2, 4], [1, 5], [7], [6]],
      [[0], [3], [2, 4], [1], [5, 7], [6]],
      [[0], [3], [2], [4], [1, 5, 7], [6]],
      [[0, 3], [2], [4], [1, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 5, 2, 7, 1, 4, 6] = out31) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 5, 2, 1, 7, 6, 4] = out32) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 5, 7, 1, 6, 4] = out33) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 5, 2, 7, 1, 6, 4] = out34) = true) := by decide +kernel

theorem next30 : fastNext 0 [0, 3, 2, 4, 1, 5, 7, 6] = [[[0], [3], [2, 4], [1, 5], [7], [6]], [[0], [3], [2, 4], [1], [5, 7], [6]], [[0], [3], [2], [4], [1, 5, 7], [6]], [[0, 3], [2], [4], [1, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch30.1

theorem checked31 : fastSearch 0 10 [0, 3, 5, 2, 7, 1, 4, 6] = out31 :=
  of_decide_eq_true checkedBatch30.2.1

theorem checked32 : fastSearch 0 10 [0, 3, 5, 2, 1, 7, 6, 4] = out32 :=
  of_decide_eq_true checkedBatch30.2.2.1

theorem checked33 : fastSearch 0 10 [0, 3, 2, 5, 7, 1, 6, 4] = out33 :=
  of_decide_eq_true checkedBatch30.2.2.2.1

theorem checked34 : fastSearch 0 10 [3, 0, 5, 2, 7, 1, 6, 4] = out34 :=
  of_decide_eq_true checkedBatch30.2.2.2.2

def out37 : List Schedule := []

def out38 : List Schedule := []

def out39 : List Schedule := []

private theorem checkedBatch35 :
    (decide (fastNext 0 [0, 3, 2, 5, 1, 7, 4, 6] = [[[0], [3], [2, 5], [1, 7], [4], [6]],
      [[0], [3], [2, 5], [1], [7], [4, 6]],
      [[0], [3], [2], [5], [1, 7], [4, 6]],
      [[0, 3], [2, 5], [1, 7], [4, 6]]]) = true) ∧
    (decide (fastNext 0 [0, 3, 2, 1, 5, 4, 7, 6] = [[[0], [3], [2], [1, 5], [4, 7], [6]]]) = true) ∧
    (decide (fastSearch 0 12 [0, 3, 2, 1, 4, 7, 6, 5] = out37) = true) ∧
    (decide (fastSearch 0 12 [3, 0, 2, 1, 4, 7, 6, 5] = out38) = true) ∧
    (decide (fastSearch 0 12 [3, 0, 2, 1, 7, 6, 5, 4] = out39) = true) := by decide +kernel

theorem next35 : fastNext 0 [0, 3, 2, 5, 1, 7, 4, 6] = [[[0], [3], [2, 5], [1, 7], [4], [6]], [[0], [3], [2, 5], [1], [7], [4, 6]], [[0], [3], [2], [5], [1, 7], [4, 6]], [[0, 3], [2, 5], [1, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch35.1

theorem next36 : fastNext 0 [0, 3, 2, 1, 5, 4, 7, 6] = [[[0], [3], [2], [1, 5], [4, 7], [6]]] :=
  of_decide_eq_true checkedBatch35.2.1

theorem checked37 : fastSearch 0 12 [0, 3, 2, 1, 4, 7, 6, 5] = out37 :=
  of_decide_eq_true checkedBatch35.2.2.1

theorem checked38 : fastSearch 0 12 [3, 0, 2, 1, 4, 7, 6, 5] = out38 :=
  of_decide_eq_true checkedBatch35.2.2.2.1

theorem checked39 : fastSearch 0 12 [3, 0, 2, 1, 7, 6, 5, 4] = out39 :=
  of_decide_eq_true checkedBatch35.2.2.2.2

end MarkedDeterminantCoverage0
