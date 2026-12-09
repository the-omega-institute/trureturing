/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction1
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction1.checked20
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out20 : List Schedule := []

def out21 : List Schedule := []

def out22 : List Schedule := []

def out24 : List Schedule := []

private theorem checkedBatch20 :
    (decide (fastSearch 7 10 [2, 3, 1, 5, 6, 0, 4, 7] = out20) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 5, 3, 6, 0, 4, 7] = out21) = true) ∧
    (decide (fastSearch 7 10 [2, 5, 3, 1, 0, 6, 7, 4] = out22) = true) ∧
    (decide (fastNext 7 [2, 1, 3, 5, 0, 6, 4, 7] = [[[2], [1, 3, 5], [0], [6], [4], [7]],
      [[2], [1, 3], [5], [0, 6], [4], [7]],
      [[2], [1], [3, 5], [0, 6], [4], [7]],
      [[2], [1, 3, 5], [0], [6], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 3, 1, 5, 0, 7, 6, 4] = out24) = true) := by decide +kernel

theorem checked20 : fastSearch 7 10 [2, 3, 1, 5, 6, 0, 4, 7] = out20 :=
  of_decide_eq_true checkedBatch20.1

theorem checked21 : fastSearch 7 10 [2, 1, 5, 3, 6, 0, 4, 7] = out21 :=
  of_decide_eq_true checkedBatch20.2.1

theorem checked22 : fastSearch 7 10 [2, 5, 3, 1, 0, 6, 7, 4] = out22 :=
  of_decide_eq_true checkedBatch20.2.2.1

theorem next23 : fastNext 7 [2, 1, 3, 5, 0, 6, 4, 7] = [[[2], [1, 3, 5], [0], [6], [4], [7]], [[2], [1, 3], [5], [0, 6], [4], [7]], [[2], [1], [3, 5], [0, 6], [4], [7]], [[2], [1, 3, 5], [0], [6], [4, 7]]] :=
  of_decide_eq_true checkedBatch20.2.2.2.1

theorem checked24 : fastSearch 7 11 [2, 3, 1, 5, 0, 7, 6, 4] = out24 :=
  of_decide_eq_true checkedBatch20.2.2.2.2

def out26 : List Schedule := []

def out27 : List Schedule := []

def out28 : List Schedule := []

def out29 : List Schedule := []

private theorem checkedBatch25 :
    (decide (fastNext 7 [2, 1, 3, 0, 5, 4, 6, 7] = [[[2], [1, 3], [0, 5], [4], [6], [7]],
      [[2], [1, 3], [0], [5], [4, 6], [7]],
      [[2], [1], [3], [0, 5], [4, 6], [7]],
      [[2], [1, 3], [0, 5], [4, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 12 [2, 1, 0, 5, 4, 3, 6, 7] = out26) = true) ∧
    (decide (fastSearch 7 11 [2, 3, 1, 4, 0, 6, 5, 7] = out27) = true) ∧
    (decide (fastSearch 7 11 [2, 3, 1, 0, 6, 4, 5, 7] = out28) = true) ∧
    (decide (fastSearch 7 11 [2, 1, 3, 6, 4, 0, 5, 7] = out29) = true) := by decide +kernel

theorem next25 : fastNext 7 [2, 1, 3, 0, 5, 4, 6, 7] = [[[2], [1, 3], [0, 5], [4], [6], [7]], [[2], [1, 3], [0], [5], [4, 6], [7]], [[2], [1], [3], [0, 5], [4, 6], [7]], [[2], [1, 3], [0, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch25.1

theorem checked26 : fastSearch 7 12 [2, 1, 0, 5, 4, 3, 6, 7] = out26 :=
  of_decide_eq_true checkedBatch25.2.1

theorem checked27 : fastSearch 7 11 [2, 3, 1, 4, 0, 6, 5, 7] = out27 :=
  of_decide_eq_true checkedBatch25.2.2.1

theorem checked28 : fastSearch 7 11 [2, 3, 1, 0, 6, 4, 5, 7] = out28 :=
  of_decide_eq_true checkedBatch25.2.2.2.1

theorem checked29 : fastSearch 7 11 [2, 1, 3, 6, 4, 0, 5, 7] = out29 :=
  of_decide_eq_true checkedBatch25.2.2.2.2

def out30 : List Schedule := []

def out32 : List Schedule := []

def out33 : List Schedule := []

def out34 : List Schedule := []

private theorem checkedBatch30 :
    (decide (fastSearch 7 11 [2, 1, 3, 6, 4, 0, 7, 5] = out30) = true) ∧
    (decide (fastNext 7 [2, 1, 3, 0, 4, 6, 5, 7] = [[[2], [1, 3], [0, 4], [6], [5], [7]],
      [[2], [1, 3], [0], [4, 6], [5], [7]],
      [[2], [1], [3], [0, 4, 6], [5], [7]],
      [[2], [1], [3], [0, 4, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [2, 4, 1, 6, 0, 3, 5, 7] = out32) = true) ∧
    (decide (fastSearch 7 10 [2, 4, 1, 0, 6, 5, 3, 7] = out33) = true) ∧
    (decide (fastSearch 7 10 [2, 1, 4, 6, 0, 5, 3, 7] = out34) = true) := by decide +kernel

theorem checked30 : fastSearch 7 11 [2, 1, 3, 6, 4, 0, 7, 5] = out30 :=
  of_decide_eq_true checkedBatch30.1

theorem next31 : fastNext 7 [2, 1, 3, 0, 4, 6, 5, 7] = [[[2], [1, 3], [0, 4], [6], [5], [7]], [[2], [1, 3], [0], [4, 6], [5], [7]], [[2], [1], [3], [0, 4, 6], [5], [7]], [[2], [1], [3], [0, 4, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch30.2.1

theorem checked32 : fastSearch 7 10 [2, 4, 1, 6, 0, 3, 5, 7] = out32 :=
  of_decide_eq_true checkedBatch30.2.2.1

theorem checked33 : fastSearch 7 10 [2, 4, 1, 0, 6, 5, 3, 7] = out33 :=
  of_decide_eq_true checkedBatch30.2.2.2.1

theorem checked34 : fastSearch 7 10 [2, 1, 4, 6, 0, 5, 3, 7] = out34 :=
  of_decide_eq_true checkedBatch30.2.2.2.2

def out35 : List Schedule := []

def out38 : List Schedule := []

def out39 : List Schedule := []

private theorem checkedBatch35 :
    (decide (fastSearch 7 10 [2, 4, 1, 6, 0, 7, 5, 3] = out35) = true) ∧
    (decide (fastNext 7 [2, 1, 4, 0, 6, 3, 5, 7] = [[[2], [1, 4], [0, 6], [3], [5], [7]],
      [[2], [1, 4], [0], [6], [3, 5], [7]],
      [[2], [1], [4], [0, 6], [3, 5], [7]],
      [[2], [1, 4], [0, 6], [3, 5, 7]]]) = true) ∧
    (decide (fastNext 7 [2, 1, 0, 4, 3, 6, 5, 7] = [[[2], [1], [0, 4], [3, 6], [5], [7]]]) = true) ∧
    (decide (fastSearch 7 12 [2, 1, 0, 3, 6, 5, 4, 7] = out38) = true) ∧
    (decide (fastSearch 7 12 [2, 1, 6, 5, 4, 3, 0, 7] = out39) = true) := by decide +kernel

theorem checked35 : fastSearch 7 10 [2, 4, 1, 6, 0, 7, 5, 3] = out35 :=
  of_decide_eq_true checkedBatch35.1

theorem next36 : fastNext 7 [2, 1, 4, 0, 6, 3, 5, 7] = [[[2], [1, 4], [0, 6], [3], [5], [7]], [[2], [1, 4], [0], [6], [3, 5], [7]], [[2], [1], [4], [0, 6], [3, 5], [7]], [[2], [1, 4], [0, 6], [3, 5, 7]]] :=
  of_decide_eq_true checkedBatch35.2.1

theorem next37 : fastNext 7 [2, 1, 0, 4, 3, 6, 5, 7] = [[[2], [1], [0, 4], [3, 6], [5], [7]]] :=
  of_decide_eq_true checkedBatch35.2.2.1

theorem checked38 : fastSearch 7 12 [2, 1, 0, 3, 6, 5, 4, 7] = out38 :=
  of_decide_eq_true checkedBatch35.2.2.2.1

theorem checked39 : fastSearch 7 12 [2, 1, 6, 5, 4, 3, 0, 7] = out39 :=
  of_decide_eq_true checkedBatch35.2.2.2.2

end MarkedDeterminantCoverage7
