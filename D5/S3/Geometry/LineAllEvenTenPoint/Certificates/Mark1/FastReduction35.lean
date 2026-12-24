/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction35
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction35.checked700
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out700 : List Schedule := []

def out701 : List Schedule := []

def out702 : List Schedule := []

def out703 : List Schedule := []

private theorem checkedBatch700 :
    (decide (fastSearch 1 12 [2, 1, 0, 7, 4, 3, 6, 5] = out700) = true) ∧
    (decide (fastSearch 1 12 [1, 0, 7, 4, 3, 2, 6, 5] = out701) = true) ∧
    (decide (fastSearch 1 12 [0, 7, 4, 3, 2, 1, 6, 5] = out702) = true) ∧
    (decide (fastSearch 1 12 [7, 4, 3, 2, 1, 0, 6, 5] = out703) = true) ∧
    (decide (fastNext 1 [0, 1, 2, 3, 4, 7, 6, 5] = [[[0, 1, 2], [3], [4], [7], [6], [5]],
      [[0], [1], [2, 3, 4], [7], [6], [5]],
      [[0, 1], [2, 3, 4], [7], [6], [5]],
      [[0, 1, 2, 3, 4], [7], [6], [5]],
      [[0], [1], [2, 3], [4, 7], [6], [5]],
      [[0, 1, 2, 3], [4, 7], [6], [5]],
      [[0], [1], [2], [3, 4, 7], [6], [5]],
      [[0, 1], [2], [3, 4, 7], [6], [5]],
      [[0], [1, 2], [3, 4, 7], [6], [5]],
      [[0, 1, 2], [3, 4, 7], [6], [5]],
      [[0, 1], [2, 3, 4, 7], [6], [5]],
      [[0], [1, 2, 3, 4, 7], [6], [5]],
      [[0, 1, 2, 3, 4, 7], [6], [5]]]) = true) := by decide +kernel

theorem checked700 : fastSearch 1 12 [2, 1, 0, 7, 4, 3, 6, 5] = out700 :=
  of_decide_eq_true checkedBatch700.1

theorem checked701 : fastSearch 1 12 [1, 0, 7, 4, 3, 2, 6, 5] = out701 :=
  of_decide_eq_true checkedBatch700.2.1

theorem checked702 : fastSearch 1 12 [0, 7, 4, 3, 2, 1, 6, 5] = out702 :=
  of_decide_eq_true checkedBatch700.2.2.1

theorem checked703 : fastSearch 1 12 [7, 4, 3, 2, 1, 0, 6, 5] = out703 :=
  of_decide_eq_true checkedBatch700.2.2.2.1

theorem next704 : fastNext 1 [0, 1, 2, 3, 4, 7, 6, 5] = [[[0, 1, 2], [3], [4], [7], [6], [5]], [[0], [1], [2, 3, 4], [7], [6], [5]], [[0, 1], [2, 3, 4], [7], [6], [5]], [[0, 1, 2, 3, 4], [7], [6], [5]], [[0], [1], [2, 3], [4, 7], [6], [5]], [[0, 1, 2, 3], [4, 7], [6], [5]], [[0], [1], [2], [3, 4, 7], [6], [5]], [[0, 1], [2], [3, 4, 7], [6], [5]], [[0], [1, 2], [3, 4, 7], [6], [5]], [[0, 1, 2], [3, 4, 7], [6], [5]], [[0, 1], [2, 3, 4, 7], [6], [5]], [[0], [1, 2, 3, 4, 7], [6], [5]], [[0, 1, 2, 3, 4, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch700.2.2.2.2

def out705 : List Schedule := []

def out706 : List Schedule := []

def out707 : List Schedule := []

def out708 : List Schedule := []

private theorem checkedBatch705 :
    (decide (fastSearch 1 12 [1, 3, 2, 0, 4, 7, 6, 5] = out705) = true) ∧
    (decide (fastSearch 1 10 [1, 4, 2, 7, 0, 3, 6, 5] = out706) = true) ∧
    (decide (fastSearch 1 10 [1, 2, 4, 7, 0, 6, 3, 5] = out707) = true) ∧
    (decide (fastSearch 1 10 [4, 2, 1, 7, 0, 6, 3, 5] = out708) = true) ∧
    (decide (fastNext 1 [1, 2, 4, 0, 7, 3, 6, 5] = [[[1], [2, 4], [0, 7], [3], [6], [5]],
      [[1], [2, 4], [0], [7], [3, 6], [5]],
      [[1], [2], [4], [0, 7], [3, 6], [5]],
      [[1, 2, 4], [0, 7], [3, 6], [5]]]) = true) := by decide +kernel

theorem checked705 : fastSearch 1 12 [1, 3, 2, 0, 4, 7, 6, 5] = out705 :=
  of_decide_eq_true checkedBatch705.1

theorem checked706 : fastSearch 1 10 [1, 4, 2, 7, 0, 3, 6, 5] = out706 :=
  of_decide_eq_true checkedBatch705.2.1

theorem checked707 : fastSearch 1 10 [1, 2, 4, 7, 0, 6, 3, 5] = out707 :=
  of_decide_eq_true checkedBatch705.2.2.1

theorem checked708 : fastSearch 1 10 [4, 2, 1, 7, 0, 6, 3, 5] = out708 :=
  of_decide_eq_true checkedBatch705.2.2.2.1

theorem next709 : fastNext 1 [1, 2, 4, 0, 7, 3, 6, 5] = [[[1], [2, 4], [0, 7], [3], [6], [5]], [[1], [2, 4], [0], [7], [3, 6], [5]], [[1], [2], [4], [0, 7], [3, 6], [5]], [[1, 2, 4], [0, 7], [3, 6], [5]]] :=
  of_decide_eq_true checkedBatch705.2.2.2.2

def out711 : List Schedule := []

def out712 : List Schedule := []

def out713 : List Schedule := []

def out714 : List Schedule := []

private theorem checkedBatch710 :
    (decide (fastNext 1 [1, 2, 0, 4, 3, 7, 6, 5] = [[[1], [2], [0, 4], [3, 7], [6], [5]]]) = true) ∧
    (decide (fastSearch 1 11 [1, 2, 7, 3, 0, 4, 6, 5] = out711) = true) ∧
    (decide (fastSearch 1 11 [2, 1, 7, 3, 0, 4, 6, 5] = out712) = true) ∧
    (decide (fastSearch 1 11 [1, 2, 3, 0, 7, 6, 4, 5] = out713) = true) ∧
    (decide (fastSearch 1 11 [1, 2, 0, 7, 3, 6, 4, 5] = out714) = true) := by decide +kernel

theorem next710 : fastNext 1 [1, 2, 0, 4, 3, 7, 6, 5] = [[[1], [2], [0, 4], [3, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch710.1

theorem checked711 : fastSearch 1 11 [1, 2, 7, 3, 0, 4, 6, 5] = out711 :=
  of_decide_eq_true checkedBatch710.2.1

theorem checked712 : fastSearch 1 11 [2, 1, 7, 3, 0, 4, 6, 5] = out712 :=
  of_decide_eq_true checkedBatch710.2.2.1

theorem checked713 : fastSearch 1 11 [1, 2, 3, 0, 7, 6, 4, 5] = out713 :=
  of_decide_eq_true checkedBatch710.2.2.2.1

theorem checked714 : fastSearch 1 11 [1, 2, 0, 7, 3, 6, 4, 5] = out714 :=
  of_decide_eq_true checkedBatch710.2.2.2.2

def out716 : List Schedule := []

def out717 : List Schedule := []

def out718 : List Schedule := []

def out719 : List Schedule := []

private theorem checkedBatch715 :
    (decide (fastNext 1 [1, 2, 0, 3, 7, 4, 6, 5] = [[[1], [2], [0, 3, 7], [4], [6], [5]],
      [[1, 2], [0, 3, 7], [4], [6], [5]],
      [[1], [2], [0, 3], [7], [4, 6], [5]],
      [[1], [2], [0], [3, 7], [4, 6], [5]]]) = true) ∧
    (decide (fastSearch 1 10 [1, 3, 7, 0, 4, 2, 6, 5] = out716) = true) ∧
    (decide (fastSearch 1 10 [1, 3, 7, 0, 2, 6, 4, 5] = out717) = true) ∧
    (decide (fastSearch 1 10 [1, 3, 0, 7, 6, 4, 2, 5] = out718) = true) ∧
    (decide (fastSearch 1 10 [3, 1, 0, 7, 6, 4, 2, 5] = out719) = true) := by decide +kernel

theorem next715 : fastNext 1 [1, 2, 0, 3, 7, 4, 6, 5] = [[[1], [2], [0, 3, 7], [4], [6], [5]], [[1, 2], [0, 3, 7], [4], [6], [5]], [[1], [2], [0, 3], [7], [4, 6], [5]], [[1], [2], [0], [3, 7], [4, 6], [5]]] :=
  of_decide_eq_true checkedBatch715.1

theorem checked716 : fastSearch 1 10 [1, 3, 7, 0, 4, 2, 6, 5] = out716 :=
  of_decide_eq_true checkedBatch715.2.1

theorem checked717 : fastSearch 1 10 [1, 3, 7, 0, 2, 6, 4, 5] = out717 :=
  of_decide_eq_true checkedBatch715.2.2.1

theorem checked718 : fastSearch 1 10 [1, 3, 0, 7, 6, 4, 2, 5] = out718 :=
  of_decide_eq_true checkedBatch715.2.2.2.1

theorem checked719 : fastSearch 1 10 [3, 1, 0, 7, 6, 4, 2, 5] = out719 :=
  of_decide_eq_true checkedBatch715.2.2.2.2

end MarkedDeterminantCoverage1
