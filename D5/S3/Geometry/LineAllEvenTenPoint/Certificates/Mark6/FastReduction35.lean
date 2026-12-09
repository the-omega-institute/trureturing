/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction35
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction35.checked700
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out700 : List Schedule := []

def out702 : List Schedule := []

def out703 : List Schedule := []

def out704 : List Schedule := []

private theorem checkedBatch700 :
    (decide (fastSearch 6 11 [2, 0, 5, 1, 7, 4, 6, 3] = out700) = true) ∧
    (decide (fastNext 6 [0, 2, 1, 5, 4, 7, 3, 6] = [[[0, 2], [1, 5], [4], [7], [3], [6]],
      [[0, 2], [1], [5], [4, 7], [3], [6]],
      [[0], [2], [1, 5], [4, 7], [3], [6]],
      [[0, 2], [1, 5], [4, 7], [3, 6]]]) = true) ∧
    (decide (fastSearch 6 11 [5, 1, 0, 2, 4, 7, 3, 6] = out702) = true) ∧
    (decide (fastSearch 6 10 [5, 0, 4, 1, 2, 7, 3, 6] = out703) = true) ∧
    (decide (fastSearch 6 10 [5, 0, 1, 4, 7, 2, 3, 6] = out704) = true) := by decide +kernel

theorem checked700 : fastSearch 6 11 [2, 0, 5, 1, 7, 4, 6, 3] = out700 :=
  of_decide_eq_true checkedBatch700.1

theorem next701 : fastNext 6 [0, 2, 1, 5, 4, 7, 3, 6] = [[[0, 2], [1, 5], [4], [7], [3], [6]], [[0, 2], [1], [5], [4, 7], [3], [6]], [[0], [2], [1, 5], [4, 7], [3], [6]], [[0, 2], [1, 5], [4, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch700.2.1

theorem checked702 : fastSearch 6 11 [5, 1, 0, 2, 4, 7, 3, 6] = out702 :=
  of_decide_eq_true checkedBatch700.2.2.1

theorem checked703 : fastSearch 6 10 [5, 0, 4, 1, 2, 7, 3, 6] = out703 :=
  of_decide_eq_true checkedBatch700.2.2.2.1

theorem checked704 : fastSearch 6 10 [5, 0, 1, 4, 7, 2, 3, 6] = out704 :=
  of_decide_eq_true checkedBatch700.2.2.2.2

def out705 : List Schedule := []

def out706 : List Schedule := []

def out708 : List Schedule := []

def out709 : List Schedule := []

private theorem checkedBatch705 :
    (decide (fastSearch 6 10 [0, 5, 4, 1, 7, 2, 3, 6] = out705) = true) ∧
    (decide (fastSearch 6 10 [5, 0, 4, 1, 7, 2, 6, 3] = out706) = true) ∧
    (decide (fastNext 6 [0, 5, 1, 4, 2, 7, 3, 6] = [[[0, 5], [1, 4], [2], [7], [3], [6]],
      [[0, 5], [1], [4], [2, 7], [3], [6]],
      [[0], [5], [1, 4], [2, 7], [3], [6]],
      [[0, 5], [1, 4], [2, 7], [3, 6]]]) = true) ∧
    (decide (fastSearch 6 11 [0, 5, 1, 2, 7, 4, 3, 6] = out708) = true) ∧
    (decide (fastSearch 6 11 [0, 1, 5, 7, 4, 2, 3, 6] = out709) = true) := by decide +kernel

theorem checked705 : fastSearch 6 10 [0, 5, 4, 1, 7, 2, 3, 6] = out705 :=
  of_decide_eq_true checkedBatch705.1

theorem checked706 : fastSearch 6 10 [5, 0, 4, 1, 7, 2, 6, 3] = out706 :=
  of_decide_eq_true checkedBatch705.2.1

theorem next707 : fastNext 6 [0, 5, 1, 4, 2, 7, 3, 6] = [[[0, 5], [1, 4], [2], [7], [3], [6]], [[0, 5], [1], [4], [2, 7], [3], [6]], [[0], [5], [1, 4], [2, 7], [3], [6]], [[0, 5], [1, 4], [2, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch705.2.2.1

theorem checked708 : fastSearch 6 11 [0, 5, 1, 2, 7, 4, 3, 6] = out708 :=
  of_decide_eq_true checkedBatch705.2.2.2.1

theorem checked709 : fastSearch 6 11 [0, 1, 5, 7, 4, 2, 3, 6] = out709 :=
  of_decide_eq_true checkedBatch705.2.2.2.2

def out710 : List Schedule := []

def out711 : List Schedule := []

def out712 : List Schedule := []

def out713 : List Schedule := []

private theorem checkedBatch710 :
    (decide (fastSearch 6 11 [5, 1, 0, 7, 4, 2, 3, 6] = out710) = true) ∧
    (decide (fastSearch 6 11 [5, 1, 0, 2, 4, 7, 6, 3] = out711) = true) ∧
    (decide (fastSearch 6 11 [0, 1, 5, 7, 4, 2, 6, 3] = out712) = true) ∧
    (decide (fastSearch 6 11 [5, 1, 0, 7, 4, 2, 6, 3] = out713) = true) ∧
    (decide (fastNext 6 [0, 1, 5, 2, 4, 7, 3, 6] = [[[0, 1, 5], [2], [4], [7], [3], [6]],
      [[0, 1], [5], [2, 4], [7], [3], [6]],
      [[0], [1, 5], [2, 4], [7], [3], [6]],
      [[0, 1], [5], [2], [4, 7], [3], [6]],
      [[0], [1, 5], [2], [4, 7], [3], [6]],
      [[0], [1], [5], [2, 4, 7], [3], [6]],
      [[0, 1, 5], [2, 4, 7], [3], [6]],
      [[0, 1, 5], [2], [4], [7], [3, 6]],
      [[0], [1], [5], [2, 4, 7], [3, 6]],
      [[0, 1, 5], [2, 4, 7], [3, 6]]]) = true) := by decide +kernel

theorem checked710 : fastSearch 6 11 [5, 1, 0, 7, 4, 2, 3, 6] = out710 :=
  of_decide_eq_true checkedBatch710.1

theorem checked711 : fastSearch 6 11 [5, 1, 0, 2, 4, 7, 6, 3] = out711 :=
  of_decide_eq_true checkedBatch710.2.1

theorem checked712 : fastSearch 6 11 [0, 1, 5, 7, 4, 2, 6, 3] = out712 :=
  of_decide_eq_true checkedBatch710.2.2.1

theorem checked713 : fastSearch 6 11 [5, 1, 0, 7, 4, 2, 6, 3] = out713 :=
  of_decide_eq_true checkedBatch710.2.2.2.1

theorem next714 : fastNext 6 [0, 1, 5, 2, 4, 7, 3, 6] = [[[0, 1, 5], [2], [4], [7], [3], [6]], [[0, 1], [5], [2, 4], [7], [3], [6]], [[0], [1, 5], [2, 4], [7], [3], [6]], [[0, 1], [5], [2], [4, 7], [3], [6]], [[0], [1, 5], [2], [4, 7], [3], [6]], [[0], [1], [5], [2, 4, 7], [3], [6]], [[0, 1, 5], [2, 4, 7], [3], [6]], [[0, 1, 5], [2], [4], [7], [3, 6]], [[0], [1], [5], [2, 4, 7], [3, 6]], [[0, 1, 5], [2, 4, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch710.2.2.2.2

def out716 : List Schedule := []

def out717 : List Schedule := []

def out718 : List Schedule := []

def out719 : List Schedule := []

private theorem checkedBatch715 :
    (decide (fastNext 6 [0, 1, 2, 5, 4, 3, 7, 6] = [[[0, 1, 2], [5], [4], [3], [7], [6]],
      [[0, 1], [2, 5], [4], [3], [7], [6]],
      [[0], [1, 2, 5], [4], [3], [7], [6]],
      [[0, 1], [2], [5], [4], [3, 7], [6]],
      [[0], [1, 2], [5], [4], [3, 7], [6]],
      [[0], [1], [2, 5], [4], [3, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 13 [2, 1, 0, 5, 4, 3, 7, 6] = out716) = true) ∧
    (decide (fastSearch 6 13 [0, 1, 5, 4, 3, 2, 7, 6] = out717) = true) ∧
    (decide (fastSearch 6 13 [1, 0, 5, 4, 3, 2, 7, 6] = out718) = true) ∧
    (decide (fastSearch 6 13 [0, 5, 4, 3, 2, 1, 7, 6] = out719) = true) := by decide +kernel

theorem next715 : fastNext 6 [0, 1, 2, 5, 4, 3, 7, 6] = [[[0, 1, 2], [5], [4], [3], [7], [6]], [[0, 1], [2, 5], [4], [3], [7], [6]], [[0], [1, 2, 5], [4], [3], [7], [6]], [[0, 1], [2], [5], [4], [3, 7], [6]], [[0], [1, 2], [5], [4], [3, 7], [6]], [[0], [1], [2, 5], [4], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch715.1

theorem checked716 : fastSearch 6 13 [2, 1, 0, 5, 4, 3, 7, 6] = out716 :=
  of_decide_eq_true checkedBatch715.2.1

theorem checked717 : fastSearch 6 13 [0, 1, 5, 4, 3, 2, 7, 6] = out717 :=
  of_decide_eq_true checkedBatch715.2.2.1

theorem checked718 : fastSearch 6 13 [1, 0, 5, 4, 3, 2, 7, 6] = out718 :=
  of_decide_eq_true checkedBatch715.2.2.2.1

theorem checked719 : fastSearch 6 13 [0, 5, 4, 3, 2, 1, 7, 6] = out719 :=
  of_decide_eq_true checkedBatch715.2.2.2.2

end MarkedDeterminantCoverage6
