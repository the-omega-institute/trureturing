/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction36
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction36.checked720
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out720 : List Schedule := []

def out721 : List Schedule := []

def out722 : List Schedule := []

def out724 : List Schedule := []

private theorem checkedBatch720 :
    (decide (fastSearch 7 10 [4, 0, 3, 1, 6, 5, 2, 7] = out720) = true) ∧
    (decide (fastSearch 7 10 [0, 4, 3, 6, 1, 5, 2, 7] = out721) = true) ∧
    (decide (fastSearch 7 10 [4, 0, 3, 6, 1, 7, 5, 2] = out722) = true) ∧
    (decide (fastNext 7 [0, 4, 3, 1, 6, 2, 5, 7] = [[[0, 4], [3], [1, 6], [2], [5], [7]],
      [[0, 4], [3], [1], [6], [2, 5], [7]],
      [[0], [4], [3], [1, 6], [2, 5], [7]],
      [[0, 4], [3], [1, 6], [2, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [4, 0, 3, 1, 6, 2, 7, 5] = out724) = true) := by decide +kernel

theorem checked720 : fastSearch 7 10 [4, 0, 3, 1, 6, 5, 2, 7] = out720 :=
  of_decide_eq_true checkedBatch720.1

theorem checked721 : fastSearch 7 10 [0, 4, 3, 6, 1, 5, 2, 7] = out721 :=
  of_decide_eq_true checkedBatch720.2.1

theorem checked722 : fastSearch 7 10 [4, 0, 3, 6, 1, 7, 5, 2] = out722 :=
  of_decide_eq_true checkedBatch720.2.2.1

theorem next723 : fastNext 7 [0, 4, 3, 1, 6, 2, 5, 7] = [[[0, 4], [3], [1, 6], [2], [5], [7]], [[0, 4], [3], [1], [6], [2, 5], [7]], [[0], [4], [3], [1, 6], [2, 5], [7]], [[0, 4], [3], [1, 6], [2, 5, 7]]] :=
  of_decide_eq_true checkedBatch720.2.2.2.1

theorem checked724 : fastSearch 7 11 [4, 0, 3, 1, 6, 2, 7, 5] = out724 :=
  of_decide_eq_true checkedBatch720.2.2.2.2

def out726 : List Schedule := []

def out727 : List Schedule := []

def out728 : List Schedule := []

def out729 : List Schedule := []

private theorem checkedBatch725 :
    (decide (fastNext 7 [0, 4, 1, 3, 2, 6, 5, 7] = [[[0, 4], [1, 3], [2], [6], [5], [7]],
      [[0, 4], [1], [3], [2, 6], [5], [7]],
      [[0], [4], [1, 3], [2, 6], [5], [7]],
      [[0, 4], [1, 3], [2, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 12 [0, 1, 4, 3, 6, 5, 2, 7] = out726) = true) ∧
    (decide (fastSearch 7 12 [4, 1, 0, 3, 6, 5, 2, 7] = out727) = true) ∧
    (decide (fastSearch 7 12 [4, 1, 0, 3, 2, 5, 7, 6] = out728) = true) ∧
    (decide (fastSearch 7 12 [4, 1, 0, 3, 2, 7, 6, 5] = out729) = true) := by decide +kernel

theorem next725 : fastNext 7 [0, 4, 1, 3, 2, 6, 5, 7] = [[[0, 4], [1, 3], [2], [6], [5], [7]], [[0, 4], [1], [3], [2, 6], [5], [7]], [[0], [4], [1, 3], [2, 6], [5], [7]], [[0, 4], [1, 3], [2, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch725.1

theorem checked726 : fastSearch 7 12 [0, 1, 4, 3, 6, 5, 2, 7] = out726 :=
  of_decide_eq_true checkedBatch725.2.1

theorem checked727 : fastSearch 7 12 [4, 1, 0, 3, 6, 5, 2, 7] = out727 :=
  of_decide_eq_true checkedBatch725.2.2.1

theorem checked728 : fastSearch 7 12 [4, 1, 0, 3, 2, 5, 7, 6] = out728 :=
  of_decide_eq_true checkedBatch725.2.2.2.1

theorem checked729 : fastSearch 7 12 [4, 1, 0, 3, 2, 7, 6, 5] = out729 :=
  of_decide_eq_true checkedBatch725.2.2.2.2

def out730 : List Schedule := []

def out731 : List Schedule := []

def out732 : List Schedule := []

def out734 : List Schedule := []

private theorem checkedBatch730 :
    (decide (fastSearch 7 12 [1, 0, 4, 3, 7, 6, 5, 2] = out730) = true) ∧
    (decide (fastSearch 7 12 [0, 4, 1, 3, 7, 6, 5, 2] = out731) = true) ∧
    (decide (fastSearch 7 12 [4, 1, 0, 3, 7, 6, 5, 2] = out732) = true) ∧
    (decide (fastNext 7 [0, 1, 4, 3, 2, 5, 6, 7] = [[[0, 1, 4], [3], [2], [5], [6], [7]],
      [[0, 1], [4], [3], [2, 5], [6], [7]],
      [[0], [1, 4], [3], [2, 5], [6], [7]],
      [[0, 1], [4], [3], [2], [5, 6], [7]],
      [[0], [1, 4], [3], [2], [5, 6], [7]],
      [[0], [1], [4], [3], [2, 5, 6], [7]],
      [[0, 1, 4], [3], [2, 5, 6], [7]],
      [[0, 1, 4], [3], [2], [5], [6, 7]],
      [[0, 1, 4], [3], [2], [5, 6, 7]],
      [[0, 1], [4], [3], [2, 5, 6, 7]],
      [[0], [1, 4], [3], [2, 5, 6, 7]],
      [[0, 1, 4], [3], [2, 5, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 13 [4, 3, 2, 1, 0, 5, 6, 7] = out734) = true) := by decide +kernel

theorem checked730 : fastSearch 7 12 [1, 0, 4, 3, 7, 6, 5, 2] = out730 :=
  of_decide_eq_true checkedBatch730.1

theorem checked731 : fastSearch 7 12 [0, 4, 1, 3, 7, 6, 5, 2] = out731 :=
  of_decide_eq_true checkedBatch730.2.1

theorem checked732 : fastSearch 7 12 [4, 1, 0, 3, 7, 6, 5, 2] = out732 :=
  of_decide_eq_true checkedBatch730.2.2.1

theorem next733 : fastNext 7 [0, 1, 4, 3, 2, 5, 6, 7] = [[[0, 1, 4], [3], [2], [5], [6], [7]], [[0, 1], [4], [3], [2, 5], [6], [7]], [[0], [1, 4], [3], [2, 5], [6], [7]], [[0, 1], [4], [3], [2], [5, 6], [7]], [[0], [1, 4], [3], [2], [5, 6], [7]], [[0], [1], [4], [3], [2, 5, 6], [7]], [[0, 1, 4], [3], [2, 5, 6], [7]], [[0, 1, 4], [3], [2], [5], [6, 7]], [[0, 1, 4], [3], [2], [5, 6, 7]], [[0, 1], [4], [3], [2, 5, 6, 7]], [[0], [1, 4], [3], [2, 5, 6, 7]], [[0, 1, 4], [3], [2, 5, 6, 7]]] :=
  of_decide_eq_true checkedBatch730.2.2.2.1

theorem checked734 : fastSearch 7 13 [4, 3, 2, 1, 0, 5, 6, 7] = out734 :=
  of_decide_eq_true checkedBatch730.2.2.2.2

def out735 : List Schedule := []

def out736 : List Schedule := []

def out737 : List Schedule := []

def out738 : List Schedule := []

def out739 : List Schedule := []

private theorem checkedBatch735 :
    (decide (fastSearch 7 11 [3, 1, 2, 5, 0, 4, 6, 7] = out735) = true) ∧
    (decide (fastSearch 7 11 [3, 1, 2, 0, 5, 6, 4, 7] = out736) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 2, 5, 6, 0, 4, 7] = out737) = true) ∧
    (decide (fastSearch 7 10 [1, 3, 5, 2, 6, 0, 4, 7] = out738) = true) ∧
    (decide (fastSearch 7 10 [3, 1, 5, 2, 6, 0, 7, 4] = out739) = true) := by decide +kernel

theorem checked735 : fastSearch 7 11 [3, 1, 2, 5, 0, 4, 6, 7] = out735 :=
  of_decide_eq_true checkedBatch735.1

theorem checked736 : fastSearch 7 11 [3, 1, 2, 0, 5, 6, 4, 7] = out736 :=
  of_decide_eq_true checkedBatch735.2.1

theorem checked737 : fastSearch 7 10 [3, 1, 2, 5, 6, 0, 4, 7] = out737 :=
  of_decide_eq_true checkedBatch735.2.2.1

theorem checked738 : fastSearch 7 10 [1, 3, 5, 2, 6, 0, 4, 7] = out738 :=
  of_decide_eq_true checkedBatch735.2.2.2.1

theorem checked739 : fastSearch 7 10 [3, 1, 5, 2, 6, 0, 7, 4] = out739 :=
  of_decide_eq_true checkedBatch735.2.2.2.2

end MarkedDeterminantCoverage7
