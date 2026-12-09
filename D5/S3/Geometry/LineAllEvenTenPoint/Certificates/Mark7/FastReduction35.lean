/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction35
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction35.checked700
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out700 : List Schedule := []

def out701 : List Schedule := []

def out702 : List Schedule := []

def out703 : List Schedule := []

private theorem checkedBatch700 :
    (decide (fastSearch 7 11 [4, 0, 3, 1, 5, 7, 6, 2] = out700) = true) ∧
    (decide (fastSearch 7 11 [4, 0, 1, 5, 3, 7, 6, 2] = out701) = true) ∧
    (decide (fastSearch 7 11 [0, 4, 5, 3, 1, 7, 6, 2] = out702) = true) ∧
    (decide (fastSearch 7 11 [4, 0, 5, 3, 1, 7, 6, 2] = out703) = true) ∧
    (decide (fastNext 7 [0, 4, 1, 3, 5, 2, 6, 7] = [[[0, 4], [1, 3], [5], [2], [6], [7]],
      [[0, 4], [1], [3, 5], [2], [6], [7]],
      [[0], [4], [1, 3, 5], [2], [6], [7]],
      [[0, 4], [1], [3], [5], [2, 6], [7]],
      [[0], [4], [1, 3], [5], [2, 6], [7]],
      [[0], [4], [1], [3, 5], [2, 6], [7]],
      [[0, 4], [1, 3, 5], [2, 6], [7]],
      [[0], [4], [1, 3, 5], [2], [6, 7]],
      [[0, 4], [1, 3], [5], [2, 6, 7]],
      [[0, 4], [1], [3, 5], [2, 6, 7]],
      [[0], [4], [1, 3, 5], [2, 6, 7]],
      [[0, 4], [1, 3, 5], [2, 6, 7]]]) = true) := by decide +kernel

theorem checked700 : fastSearch 7 11 [4, 0, 3, 1, 5, 7, 6, 2] = out700 :=
  of_decide_eq_true checkedBatch700.1

theorem checked701 : fastSearch 7 11 [4, 0, 1, 5, 3, 7, 6, 2] = out701 :=
  of_decide_eq_true checkedBatch700.2.1

theorem checked702 : fastSearch 7 11 [0, 4, 5, 3, 1, 7, 6, 2] = out702 :=
  of_decide_eq_true checkedBatch700.2.2.1

theorem checked703 : fastSearch 7 11 [4, 0, 5, 3, 1, 7, 6, 2] = out703 :=
  of_decide_eq_true checkedBatch700.2.2.2.1

theorem next704 : fastNext 7 [0, 4, 1, 3, 5, 2, 6, 7] = [[[0, 4], [1, 3], [5], [2], [6], [7]], [[0, 4], [1], [3, 5], [2], [6], [7]], [[0], [4], [1, 3, 5], [2], [6], [7]], [[0, 4], [1], [3], [5], [2, 6], [7]], [[0], [4], [1, 3], [5], [2, 6], [7]], [[0], [4], [1], [3, 5], [2, 6], [7]], [[0, 4], [1, 3, 5], [2, 6], [7]], [[0], [4], [1, 3, 5], [2], [6, 7]], [[0, 4], [1, 3], [5], [2, 6, 7]], [[0, 4], [1], [3, 5], [2, 6, 7]], [[0], [4], [1, 3, 5], [2, 6, 7]], [[0, 4], [1, 3, 5], [2, 6, 7]]] :=
  of_decide_eq_true checkedBatch700.2.2.2.2

def out705 : List Schedule := []

def out706 : List Schedule := []

def out707 : List Schedule := []

def out708 : List Schedule := []

def out709 : List Schedule := []

private theorem checkedBatch705 :
    (decide (fastSearch 7 10 [4, 1, 3, 0, 6, 2, 5, 7] = out705) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 0, 6, 3, 2, 5, 7] = out706) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 6, 3, 0, 2, 5, 7] = out707) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 0, 6, 3, 5, 2, 7] = out708) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 6, 3, 0, 5, 2, 7] = out709) = true) := by decide +kernel

theorem checked705 : fastSearch 7 10 [4, 1, 3, 0, 6, 2, 5, 7] = out705 :=
  of_decide_eq_true checkedBatch705.1

theorem checked706 : fastSearch 7 10 [4, 1, 0, 6, 3, 2, 5, 7] = out706 :=
  of_decide_eq_true checkedBatch705.2.1

theorem checked707 : fastSearch 7 10 [1, 4, 6, 3, 0, 2, 5, 7] = out707 :=
  of_decide_eq_true checkedBatch705.2.2.1

theorem checked708 : fastSearch 7 10 [1, 4, 0, 6, 3, 5, 2, 7] = out708 :=
  of_decide_eq_true checkedBatch705.2.2.2.1

theorem checked709 : fastSearch 7 10 [4, 1, 6, 3, 0, 5, 2, 7] = out709 :=
  of_decide_eq_true checkedBatch705.2.2.2.2

def out710 : List Schedule := []

def out711 : List Schedule := []

def out712 : List Schedule := []

def out713 : List Schedule := []

def out714 : List Schedule := []

private theorem checkedBatch710 :
    (decide (fastSearch 7 10 [1, 4, 6, 3, 0, 2, 7, 5] = out710) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 3, 0, 6, 7, 5, 2] = out711) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 0, 6, 3, 7, 5, 2] = out712) = true) ∧
    (decide (fastSearch 7 10 [1, 4, 6, 3, 0, 7, 5, 2] = out713) = true) ∧
    (decide (fastSearch 7 10 [4, 1, 6, 3, 0, 7, 5, 2] = out714) = true) := by decide +kernel

theorem checked710 : fastSearch 7 10 [1, 4, 6, 3, 0, 2, 7, 5] = out710 :=
  of_decide_eq_true checkedBatch710.1

theorem checked711 : fastSearch 7 10 [4, 1, 3, 0, 6, 7, 5, 2] = out711 :=
  of_decide_eq_true checkedBatch710.2.1

theorem checked712 : fastSearch 7 10 [4, 1, 0, 6, 3, 7, 5, 2] = out712 :=
  of_decide_eq_true checkedBatch710.2.2.1

theorem checked713 : fastSearch 7 10 [1, 4, 6, 3, 0, 7, 5, 2] = out713 :=
  of_decide_eq_true checkedBatch710.2.2.2.1

theorem checked714 : fastSearch 7 10 [4, 1, 6, 3, 0, 7, 5, 2] = out714 :=
  of_decide_eq_true checkedBatch710.2.2.2.2

def out717 : List Schedule := []

def out718 : List Schedule := []

def out719 : List Schedule := []

private theorem checkedBatch715 :
    (decide (fastNext 7 [1, 4, 0, 3, 6, 2, 5, 7] = [[[1, 4], [0, 3], [6], [2], [5], [7]],
      [[1, 4], [0], [3, 6], [2], [5], [7]],
      [[1], [4], [0, 3, 6], [2], [5], [7]],
      [[1, 4], [0], [3], [6], [2, 5], [7]],
      [[1], [4], [0, 3], [6], [2, 5], [7]],
      [[1], [4], [0], [3, 6], [2, 5], [7]],
      [[1, 4], [0, 3, 6], [2, 5], [7]],
      [[1], [4], [0, 3, 6], [2], [5, 7]],
      [[1, 4], [0, 3], [6], [2, 5, 7]],
      [[1, 4], [0], [3, 6], [2, 5, 7]],
      [[1], [4], [0, 3, 6], [2, 5, 7]],
      [[1, 4], [0, 3, 6], [2, 5, 7]]]) = true) ∧
    (decide (fastNext 7 [1, 0, 4, 3, 2, 6, 5, 7] = [[[1], [0, 4], [3], [2, 6], [5], [7]]]) = true) ∧
    (decide (fastSearch 7 11 [4, 0, 3, 1, 2, 6, 5, 7] = out717) = true) ∧
    (decide (fastSearch 7 11 [4, 0, 1, 3, 6, 2, 5, 7] = out718) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 3, 6, 1, 2, 5, 7] = out719) = true) := by decide +kernel

theorem next715 : fastNext 7 [1, 4, 0, 3, 6, 2, 5, 7] = [[[1, 4], [0, 3], [6], [2], [5], [7]], [[1, 4], [0], [3, 6], [2], [5], [7]], [[1], [4], [0, 3, 6], [2], [5], [7]], [[1, 4], [0], [3], [6], [2, 5], [7]], [[1], [4], [0, 3], [6], [2, 5], [7]], [[1], [4], [0], [3, 6], [2, 5], [7]], [[1, 4], [0, 3, 6], [2, 5], [7]], [[1], [4], [0, 3, 6], [2], [5, 7]], [[1, 4], [0, 3], [6], [2, 5, 7]], [[1, 4], [0], [3, 6], [2, 5, 7]], [[1], [4], [0, 3, 6], [2, 5, 7]], [[1, 4], [0, 3, 6], [2, 5, 7]]] :=
  of_decide_eq_true checkedBatch715.1

theorem next716 : fastNext 7 [1, 0, 4, 3, 2, 6, 5, 7] = [[[1], [0, 4], [3], [2, 6], [5], [7]]] :=
  of_decide_eq_true checkedBatch715.2.1

theorem checked717 : fastSearch 7 11 [4, 0, 3, 1, 2, 6, 5, 7] = out717 :=
  of_decide_eq_true checkedBatch715.2.2.1

theorem checked718 : fastSearch 7 11 [4, 0, 1, 3, 6, 2, 5, 7] = out718 :=
  of_decide_eq_true checkedBatch715.2.2.2.1

theorem checked719 : fastSearch 7 10 [4, 0, 3, 6, 1, 2, 5, 7] = out719 :=
  of_decide_eq_true checkedBatch715.2.2.2.2

end MarkedDeterminantCoverage7
