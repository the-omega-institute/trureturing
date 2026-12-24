/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction35
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction35.checked700
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out700 : List Schedule := []

def out701 : List Schedule := []

def out702 : List Schedule := []

def out703 : List Schedule := []

def out704 : List Schedule := []

private theorem checkedBatch700 :
    (decide (fastSearch 0 13 [5, 4, 3, 2, 1, 0, 6, 7] = out700) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 2, 3, 6, 1, 5, 7] = out701) = true) ∧
    (decide (fastSearch 0 11 [0, 4, 2, 3, 1, 6, 7, 5] = out702) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 2, 3, 6, 7, 1, 5] = out703) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 4, 6, 3, 7, 1, 5] = out704) = true) := by decide +kernel

theorem checked700 : fastSearch 0 13 [5, 4, 3, 2, 1, 0, 6, 7] = out700 :=
  of_decide_eq_true checkedBatch700.1

theorem checked701 : fastSearch 0 11 [0, 4, 2, 3, 6, 1, 5, 7] = out701 :=
  of_decide_eq_true checkedBatch700.2.1

theorem checked702 : fastSearch 0 11 [0, 4, 2, 3, 1, 6, 7, 5] = out702 :=
  of_decide_eq_true checkedBatch700.2.2.1

theorem checked703 : fastSearch 0 10 [0, 4, 2, 3, 6, 7, 1, 5] = out703 :=
  of_decide_eq_true checkedBatch700.2.2.2.1

theorem checked704 : fastSearch 0 10 [0, 2, 4, 6, 3, 7, 1, 5] = out704 :=
  of_decide_eq_true checkedBatch700.2.2.2.2

def out705 : List Schedule := []

def out707 : List Schedule := []

def out709 : List Schedule := []

private theorem checkedBatch705 :
    (decide (fastSearch 0 10 [4, 2, 0, 6, 3, 7, 1, 5] = out705) = true) ∧
    (decide (fastNext 0 [0, 2, 4, 3, 6, 1, 7, 5] = [[[0], [2, 4], [3, 6], [1], [7], [5]],
      [[0], [2, 4], [3], [6], [1, 7], [5]],
      [[0], [2], [4], [3, 6], [1, 7], [5]],
      [[0, 2, 4], [3, 6], [1, 7], [5]]]) = true) ∧
    (decide (fastSearch 0 11 [4, 2, 0, 3, 6, 1, 7, 5] = out707) = true) ∧
    (decide (fastNext 0 [0, 2, 4, 3, 1, 6, 5, 7] = [[[0], [2, 4], [3], [1, 6], [5], [7]],
      [[0], [2, 4], [3], [1], [6], [5, 7]],
      [[0], [2], [4], [3], [1, 6], [5, 7]],
      [[0, 2, 4], [3], [1, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 0 12 [2, 0, 4, 3, 1, 6, 5, 7] = out709) = true) := by decide +kernel

theorem checked705 : fastSearch 0 10 [4, 2, 0, 6, 3, 7, 1, 5] = out705 :=
  of_decide_eq_true checkedBatch705.1

theorem next706 : fastNext 0 [0, 2, 4, 3, 6, 1, 7, 5] = [[[0], [2, 4], [3, 6], [1], [7], [5]], [[0], [2, 4], [3], [6], [1, 7], [5]], [[0], [2], [4], [3, 6], [1, 7], [5]], [[0, 2, 4], [3, 6], [1, 7], [5]]] :=
  of_decide_eq_true checkedBatch705.2.1

theorem checked707 : fastSearch 0 11 [4, 2, 0, 3, 6, 1, 7, 5] = out707 :=
  of_decide_eq_true checkedBatch705.2.2.1

theorem next708 : fastNext 0 [0, 2, 4, 3, 1, 6, 5, 7] = [[[0], [2, 4], [3], [1, 6], [5], [7]], [[0], [2, 4], [3], [1], [6], [5, 7]], [[0], [2], [4], [3], [1, 6], [5, 7]], [[0, 2, 4], [3], [1, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch705.2.2.2.1

theorem checked709 : fastSearch 0 12 [2, 0, 4, 3, 1, 6, 5, 7] = out709 :=
  of_decide_eq_true checkedBatch705.2.2.2.2

def out710 : List Schedule := []

def out711 : List Schedule := []

def out712 : List Schedule := []

def out713 : List Schedule := []

def out714 : List Schedule := []

private theorem checkedBatch710 :
    (decide (fastSearch 0 10 [0, 3, 6, 2, 4, 1, 5, 7] = out710) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 6, 2, 1, 5, 4, 7] = out711) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 2, 6, 5, 4, 1, 7] = out712) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 6, 2, 1, 4, 7, 5] = out713) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 6, 4, 1, 7, 5] = out714) = true) := by decide +kernel

theorem checked710 : fastSearch 0 10 [0, 3, 6, 2, 4, 1, 5, 7] = out710 :=
  of_decide_eq_true checkedBatch710.1

theorem checked711 : fastSearch 0 10 [0, 3, 6, 2, 1, 5, 4, 7] = out711 :=
  of_decide_eq_true checkedBatch710.2.1

theorem checked712 : fastSearch 0 10 [3, 0, 2, 6, 5, 4, 1, 7] = out712 :=
  of_decide_eq_true checkedBatch710.2.2.1

theorem checked713 : fastSearch 0 10 [0, 3, 6, 2, 1, 4, 7, 5] = out713 :=
  of_decide_eq_true checkedBatch710.2.2.2.1

theorem checked714 : fastSearch 0 10 [0, 3, 2, 6, 4, 1, 7, 5] = out714 :=
  of_decide_eq_true checkedBatch710.2.2.2.2

def out715 : List Schedule := []

def out716 : List Schedule := []

def out717 : List Schedule := []

def out718 : List Schedule := []

def out719 : List Schedule := []

private theorem checkedBatch715 :
    (decide (fastSearch 0 10 [3, 0, 6, 2, 4, 1, 7, 5] = out715) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 6, 1, 7, 5, 4] = out716) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 2, 6, 1, 7, 5, 4] = out717) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 2, 6, 7, 5, 4, 1] = out718) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 6, 2, 7, 5, 4, 1] = out719) = true) := by decide +kernel

theorem checked715 : fastSearch 0 10 [3, 0, 6, 2, 4, 1, 7, 5] = out715 :=
  of_decide_eq_true checkedBatch715.1

theorem checked716 : fastSearch 0 10 [0, 3, 2, 6, 1, 7, 5, 4] = out716 :=
  of_decide_eq_true checkedBatch715.2.1

theorem checked717 : fastSearch 0 10 [3, 0, 2, 6, 1, 7, 5, 4] = out717 :=
  of_decide_eq_true checkedBatch715.2.2.1

theorem checked718 : fastSearch 0 10 [3, 0, 2, 6, 7, 5, 4, 1] = out718 :=
  of_decide_eq_true checkedBatch715.2.2.2.1

theorem checked719 : fastSearch 0 10 [3, 0, 6, 2, 7, 5, 4, 1] = out719 :=
  of_decide_eq_true checkedBatch715.2.2.2.2

end MarkedDeterminantCoverage0
