/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction36
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction36.checked720
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out720 : List Schedule := []

def out721 : List Schedule := []

def out722 : List Schedule := []

def out723 : List Schedule := []

def out724 : List Schedule := [[[[0, 6], [3, 7], [4], [1], [5], [2]], [[6], [0, 7], [3], [4], [1, 5], [2]], [[6, 7], [0, 3, 4, 5], [1], [2]], [[7], [6], [5], [4], [3], [0, 1, 2]]], [[[0, 6], [3], [7], [4], [1, 5], [2]], [[6], [0, 3, 7], [4], [5], [1], [2]], [[6], [7], [3], [0, 4, 5], [1], [2]], [[6, 7], [3, 5], [4], [0], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

private theorem checkedBatch720 :
    (decide (fastSearch 4 8 [3, 0, 6, 7, 4, 2, 1, 5] = out720) = true) ∧
    (decide (fastSearch 4 8 [0, 6, 3, 7, 4, 2, 1, 5] = out721) = true) ∧
    (decide (fastSearch 4 8 [0, 3, 7, 6, 4, 2, 1, 5] = out722) = true) ∧
    (decide (fastSearch 4 8 [3, 0, 6, 7, 4, 1, 5, 2] = out723) = true) ∧
    (decide (fastSearch 4 8 [0, 6, 3, 7, 4, 1, 5, 2] = out724) = true) := by decide +kernel

theorem checked720 : fastSearch 4 8 [3, 0, 6, 7, 4, 2, 1, 5] = out720 :=
  of_decide_eq_true checkedBatch720.1

theorem checked721 : fastSearch 4 8 [0, 6, 3, 7, 4, 2, 1, 5] = out721 :=
  of_decide_eq_true checkedBatch720.2.1

theorem checked722 : fastSearch 4 8 [0, 3, 7, 6, 4, 2, 1, 5] = out722 :=
  of_decide_eq_true checkedBatch720.2.2.1

theorem checked723 : fastSearch 4 8 [3, 0, 6, 7, 4, 1, 5, 2] = out723 :=
  of_decide_eq_true checkedBatch720.2.2.2.1

theorem checked724 : fastSearch 4 8 [0, 6, 3, 7, 4, 1, 5, 2] = out724 :=
  of_decide_eq_true checkedBatch720.2.2.2.2

def out725 : List Schedule := []

def out726 : List Schedule := []

def out727 : List Schedule := []

def out728 : List Schedule := []

def out729 : List Schedule := []

private theorem checkedBatch725 :
    (decide (fastSearch 4 8 [0, 3, 7, 6, 4, 1, 5, 2] = out725) = true) ∧
    (decide (fastSearch 4 8 [0, 3, 6, 7, 4, 5, 2, 1] = out726) = true) ∧
    (decide (fastSearch 4 8 [6, 3, 0, 7, 4, 5, 2, 1] = out727) = true) ∧
    (decide (fastSearch 4 8 [3, 0, 7, 6, 4, 5, 2, 1] = out728) = true) ∧
    (decide (fastSearch 4 8 [0, 7, 6, 3, 4, 5, 2, 1] = out729) = true) := by decide +kernel

theorem checked725 : fastSearch 4 8 [0, 3, 7, 6, 4, 1, 5, 2] = out725 :=
  of_decide_eq_true checkedBatch725.1

theorem checked726 : fastSearch 4 8 [0, 3, 6, 7, 4, 5, 2, 1] = out726 :=
  of_decide_eq_true checkedBatch725.2.1

theorem checked727 : fastSearch 4 8 [6, 3, 0, 7, 4, 5, 2, 1] = out727 :=
  of_decide_eq_true checkedBatch725.2.2.1

theorem checked728 : fastSearch 4 8 [3, 0, 7, 6, 4, 5, 2, 1] = out728 :=
  of_decide_eq_true checkedBatch725.2.2.2.1

theorem checked729 : fastSearch 4 8 [0, 7, 6, 3, 4, 5, 2, 1] = out729 :=
  of_decide_eq_true checkedBatch725.2.2.2.2

def out730 : List Schedule := []

def out732 : List Schedule := [[[[6], [3], [0, 7], [4], [1], [2, 5]], [[6], [3, 7], [0], [4], [1, 5], [2]], [[6], [7], [3], [0, 4, 5], [1], [2]], [[6, 7], [3, 5], [4], [0], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

def out733 : List Schedule := []

def out734 : List Schedule := [[[[0, 6], [3, 7], [4], [1], [5], [2]], [[6], [0, 7], [3], [4], [1, 5], [2]], [[6, 7], [0, 3, 4, 5], [1], [2]], [[7], [6], [5], [4], [3], [0, 1, 2]]], [[[0, 6], [3], [7], [4], [1, 5], [2]], [[6], [0, 3, 7], [4], [5], [1], [2]], [[6], [7], [3], [0, 4, 5], [1], [2]], [[6, 7], [3, 5], [4], [0], [1], [2]], [[7], [6], [5], [3, 4], [0, 1, 2]]]]

private theorem checkedBatch730 :
    (decide (fastSearch 4 8 [7, 6, 3, 0, 4, 5, 2, 1] = out730) = true) ∧
    (decide (fastNext 4 [0, 3, 6, 7, 4, 1, 2, 5] = [[[0, 3, 6], [7], [4], [1], [2], [5]],
      [[0, 3], [6, 7], [4], [1], [2], [5]],
      [[0], [3, 6, 7], [4], [1], [2], [5]],
      [[0, 3], [6], [7], [4], [1, 2], [5]],
      [[0], [3, 6], [7], [4], [1, 2], [5]],
      [[0], [3], [6, 7], [4], [1, 2], [5]],
      [[0, 3], [6], [7], [4], [1], [2, 5]],
      [[0], [3, 6], [7], [4], [1], [2, 5]],
      [[0], [3], [6, 7], [4], [1], [2, 5]],
      [[0], [3], [6], [7], [4], [1, 2, 5]],
      [[0, 3, 6], [7], [4], [1, 2, 5]],
      [[0, 3], [6, 7], [4], [1, 2, 5]],
      [[0], [3, 6, 7], [4], [1, 2, 5]],
      [[0, 3, 6, 7], [4], [1, 2, 5]]]) = true) ∧
    (decide (fastSearch 4 9 [6, 3, 0, 7, 4, 1, 2, 5] = out732) = true) ∧
    (decide (fastSearch 4 9 [3, 0, 6, 7, 4, 1, 5, 2] = out733) = true) ∧
    (decide (fastSearch 4 9 [0, 6, 3, 7, 4, 1, 5, 2] = out734) = true) := by decide +kernel

theorem checked730 : fastSearch 4 8 [7, 6, 3, 0, 4, 5, 2, 1] = out730 :=
  of_decide_eq_true checkedBatch730.1

theorem next731 : fastNext 4 [0, 3, 6, 7, 4, 1, 2, 5] = [[[0, 3, 6], [7], [4], [1], [2], [5]], [[0, 3], [6, 7], [4], [1], [2], [5]], [[0], [3, 6, 7], [4], [1], [2], [5]], [[0, 3], [6], [7], [4], [1, 2], [5]], [[0], [3, 6], [7], [4], [1, 2], [5]], [[0], [3], [6, 7], [4], [1, 2], [5]], [[0, 3], [6], [7], [4], [1], [2, 5]], [[0], [3, 6], [7], [4], [1], [2, 5]], [[0], [3], [6, 7], [4], [1], [2, 5]], [[0], [3], [6], [7], [4], [1, 2, 5]], [[0, 3, 6], [7], [4], [1, 2, 5]], [[0, 3], [6, 7], [4], [1, 2, 5]], [[0], [3, 6, 7], [4], [1, 2, 5]], [[0, 3, 6, 7], [4], [1, 2, 5]]] :=
  of_decide_eq_true checkedBatch730.2.1

theorem checked732 : fastSearch 4 9 [6, 3, 0, 7, 4, 1, 2, 5] = out732 :=
  of_decide_eq_true checkedBatch730.2.2.1

theorem checked733 : fastSearch 4 9 [3, 0, 6, 7, 4, 1, 5, 2] = out733 :=
  of_decide_eq_true checkedBatch730.2.2.2.1

theorem checked734 : fastSearch 4 9 [0, 6, 3, 7, 4, 1, 5, 2] = out734 :=
  of_decide_eq_true checkedBatch730.2.2.2.2

def out735 : List Schedule := []

def out738 : List Schedule := [[[[6], [1], [0, 3], [4], [2, 7], [5]], [[6], [1], [3], [0, 4, 7], [2], [5]], [[6], [1], [3, 7], [4], [0], [2, 5]], [[6], [1, 7], [3], [4], [0, 5], [2]], [[6], [7], [1, 3, 4, 5], [0, 2]], [[6, 7], [5], [4], [3], [1, 2], [0]]]]

def out739 : List Schedule := []

private theorem checkedBatch735 :
    (decide (fastSearch 4 9 [6, 3, 0, 7, 4, 1, 5, 2] = out735) = true) ∧
    (decide (fastNext 4 [0, 3, 6, 1, 4, 7, 2, 5] = [[[0, 3, 6], [1], [4], [7], [2], [5]],
      [[0, 3, 6], [1, 4], [7], [2], [5]],
      [[0, 3, 6], [1], [4, 7], [2], [5]],
      [[0], [3], [6], [1, 4, 7], [2], [5]],
      [[0, 3, 6], [1, 4, 7], [2], [5]],
      [[0, 3], [6], [1], [4], [7], [2, 5]],
      [[0], [3, 6], [1], [4], [7], [2, 5]],
      [[0, 3], [6], [1, 4, 7], [2, 5]],
      [[0], [3, 6], [1, 4, 7], [2, 5]],
      [[0, 3, 6], [1, 4, 7], [2, 5]]]) = true) ∧
    (decide (fastNext 4 [0, 3, 1, 6, 4, 2, 7, 5] = [[[0, 3], [1, 6], [4], [2], [7], [5]],
      [[0, 3], [1], [6], [4], [2, 7], [5]],
      [[0], [3], [1, 6], [4], [2, 7], [5]]]) = true) ∧
    (decide (fastSearch 4 10 [6, 1, 0, 3, 4, 2, 7, 5] = out738) = true) ∧
    (decide (fastSearch 4 10 [6, 1, 0, 4, 3, 2, 7, 5] = out739) = true) := by decide +kernel

theorem checked735 : fastSearch 4 9 [6, 3, 0, 7, 4, 1, 5, 2] = out735 :=
  of_decide_eq_true checkedBatch735.1

theorem next736 : fastNext 4 [0, 3, 6, 1, 4, 7, 2, 5] = [[[0, 3, 6], [1], [4], [7], [2], [5]], [[0, 3, 6], [1, 4], [7], [2], [5]], [[0, 3, 6], [1], [4, 7], [2], [5]], [[0], [3], [6], [1, 4, 7], [2], [5]], [[0, 3, 6], [1, 4, 7], [2], [5]], [[0, 3], [6], [1], [4], [7], [2, 5]], [[0], [3, 6], [1], [4], [7], [2, 5]], [[0, 3], [6], [1, 4, 7], [2, 5]], [[0], [3, 6], [1, 4, 7], [2, 5]], [[0, 3, 6], [1, 4, 7], [2, 5]]] :=
  of_decide_eq_true checkedBatch735.2.1

theorem next737 : fastNext 4 [0, 3, 1, 6, 4, 2, 7, 5] = [[[0, 3], [1, 6], [4], [2], [7], [5]], [[0, 3], [1], [6], [4], [2, 7], [5]], [[0], [3], [1, 6], [4], [2, 7], [5]]] :=
  of_decide_eq_true checkedBatch735.2.2.1

theorem checked738 : fastSearch 4 10 [6, 1, 0, 3, 4, 2, 7, 5] = out738 :=
  of_decide_eq_true checkedBatch735.2.2.2.1

theorem checked739 : fastSearch 4 10 [6, 1, 0, 4, 3, 2, 7, 5] = out739 :=
  of_decide_eq_true checkedBatch735.2.2.2.2

end MarkedDeterminantCoverage4
