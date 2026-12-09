/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction36
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction36.next720
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out721 : List Schedule := []

def out722 : List Schedule := []

def out723 : List Schedule := []

def out724 : List Schedule := []

private theorem checkedBatch720 :
    (decide (fastNext 0 [0, 3, 2, 6, 1, 4, 5, 7] = [[[0], [3], [2, 6], [1, 4], [5], [7]],
      [[0], [3], [2, 6], [1], [4, 5], [7]],
      [[0], [3], [2], [6], [1, 4, 5], [7]],
      [[0, 3], [2], [6], [1, 4, 5], [7]],
      [[0], [3], [2, 6], [1], [4], [5, 7]],
      [[0], [3], [2], [6], [1, 4], [5, 7]],
      [[0, 3], [2, 6], [1, 4], [5, 7]],
      [[0], [3], [2], [6], [1], [4, 5, 7]],
      [[0, 3], [2], [6], [1], [4, 5, 7]],
      [[0, 3], [2], [6], [1, 4, 5, 7]],
      [[0, 3], [2, 6], [1, 4, 5, 7]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 3, 2, 1, 5, 4, 7] = out721) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 6, 5, 1, 4, 7] = out722) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 6, 3, 5, 1, 4, 7] = out723) = true) ∧
    (decide (fastSearch 0 10 [6, 3, 2, 0, 5, 1, 4, 7] = out724) = true) := by decide +kernel

theorem next720 : fastNext 0 [0, 3, 2, 6, 1, 4, 5, 7] = [[[0], [3], [2, 6], [1, 4], [5], [7]], [[0], [3], [2, 6], [1], [4, 5], [7]], [[0], [3], [2], [6], [1, 4, 5], [7]], [[0, 3], [2], [6], [1, 4, 5], [7]], [[0], [3], [2, 6], [1], [4], [5, 7]], [[0], [3], [2], [6], [1, 4], [5, 7]], [[0, 3], [2, 6], [1, 4], [5, 7]], [[0], [3], [2], [6], [1], [4, 5, 7]], [[0, 3], [2], [6], [1], [4, 5, 7]], [[0, 3], [2], [6], [1, 4, 5, 7]], [[0, 3], [2, 6], [1, 4, 5, 7]]] :=
  of_decide_eq_true checkedBatch720.1

theorem checked721 : fastSearch 0 10 [0, 6, 3, 2, 1, 5, 4, 7] = out721 :=
  of_decide_eq_true checkedBatch720.2.1

theorem checked722 : fastSearch 0 10 [0, 3, 2, 6, 5, 1, 4, 7] = out722 :=
  of_decide_eq_true checkedBatch720.2.2.1

theorem checked723 : fastSearch 0 10 [0, 2, 6, 3, 5, 1, 4, 7] = out723 :=
  of_decide_eq_true checkedBatch720.2.2.2.1

theorem checked724 : fastSearch 0 10 [6, 3, 2, 0, 5, 1, 4, 7] = out724 :=
  of_decide_eq_true checkedBatch720.2.2.2.2

def out725 : List Schedule := []

def out726 : List Schedule := []

def out727 : List Schedule := []

def out728 : List Schedule := []

def out729 : List Schedule := []

private theorem checkedBatch725 :
    (decide (fastSearch 0 10 [0, 3, 2, 6, 1, 5, 7, 4] = out725) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 6, 3, 1, 5, 7, 4] = out726) = true) ∧
    (decide (fastSearch 0 10 [6, 3, 2, 0, 1, 5, 7, 4] = out727) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 3, 6, 5, 1, 7, 4] = out728) = true) ∧
    (decide (fastSearch 0 10 [3, 2, 0, 6, 5, 1, 7, 4] = out729) = true) := by decide +kernel

theorem checked725 : fastSearch 0 10 [0, 3, 2, 6, 1, 5, 7, 4] = out725 :=
  of_decide_eq_true checkedBatch725.1

theorem checked726 : fastSearch 0 10 [0, 2, 6, 3, 1, 5, 7, 4] = out726 :=
  of_decide_eq_true checkedBatch725.2.1

theorem checked727 : fastSearch 0 10 [6, 3, 2, 0, 1, 5, 7, 4] = out727 :=
  of_decide_eq_true checkedBatch725.2.2.1

theorem checked728 : fastSearch 0 10 [0, 2, 3, 6, 5, 1, 7, 4] = out728 :=
  of_decide_eq_true checkedBatch725.2.2.2.1

theorem checked729 : fastSearch 0 10 [3, 2, 0, 6, 5, 1, 7, 4] = out729 :=
  of_decide_eq_true checkedBatch725.2.2.2.2

def out730 : List Schedule := []

def out731 : List Schedule := []

def out733 : List Schedule := []

def out734 : List Schedule := []

private theorem checkedBatch730 :
    (decide (fastSearch 0 10 [2, 0, 6, 3, 5, 1, 7, 4] = out730) = true) ∧
    (decide (fastSearch 0 10 [0, 6, 3, 2, 5, 1, 7, 4] = out731) = true) ∧
    (decide (fastNext 0 [0, 2, 3, 6, 1, 5, 4, 7] = [[[0], [2, 3, 6], [1], [5], [4], [7]],
      [[0], [2, 3], [6], [1, 5], [4], [7]],
      [[0], [2], [3, 6], [1, 5], [4], [7]],
      [[0, 2, 3, 6], [1, 5], [4], [7]],
      [[0], [2, 3], [6], [1], [5], [4, 7]],
      [[0], [2], [3, 6], [1], [5], [4, 7]],
      [[0, 2, 3, 6], [1], [5], [4, 7]],
      [[0], [2], [3], [6], [1, 5], [4, 7]],
      [[0, 2, 3], [6], [1, 5], [4, 7]],
      [[0, 2], [3, 6], [1, 5], [4, 7]],
      [[0], [2, 3, 6], [1, 5], [4, 7]],
      [[0, 2, 3, 6], [1, 5], [4, 7]]]) = true) ∧
    (decide (fastSearch 0 11 [3, 2, 0, 6, 1, 5, 4, 7] = out733) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 2, 1, 6, 4, 7, 5] = out734) = true) := by decide +kernel

theorem checked730 : fastSearch 0 10 [2, 0, 6, 3, 5, 1, 7, 4] = out730 :=
  of_decide_eq_true checkedBatch730.1

theorem checked731 : fastSearch 0 10 [0, 6, 3, 2, 5, 1, 7, 4] = out731 :=
  of_decide_eq_true checkedBatch730.2.1

theorem next732 : fastNext 0 [0, 2, 3, 6, 1, 5, 4, 7] = [[[0], [2, 3, 6], [1], [5], [4], [7]], [[0], [2, 3], [6], [1, 5], [4], [7]], [[0], [2], [3, 6], [1, 5], [4], [7]], [[0, 2, 3, 6], [1, 5], [4], [7]], [[0], [2, 3], [6], [1], [5], [4, 7]], [[0], [2], [3, 6], [1], [5], [4, 7]], [[0, 2, 3, 6], [1], [5], [4, 7]], [[0], [2], [3], [6], [1, 5], [4, 7]], [[0, 2, 3], [6], [1, 5], [4, 7]], [[0, 2], [3, 6], [1, 5], [4, 7]], [[0], [2, 3, 6], [1, 5], [4, 7]], [[0, 2, 3, 6], [1, 5], [4, 7]]] :=
  of_decide_eq_true checkedBatch730.2.2.1

theorem checked733 : fastSearch 0 11 [3, 2, 0, 6, 1, 5, 4, 7] = out733 :=
  of_decide_eq_true checkedBatch730.2.2.2.1

theorem checked734 : fastSearch 0 11 [0, 3, 2, 1, 6, 4, 7, 5] = out734 :=
  of_decide_eq_true checkedBatch730.2.2.2.2

def out735 : List Schedule := []

def out736 : List Schedule := []

def out737 : List Schedule := []

def out738 : List Schedule := []

def out739 : List Schedule := []

private theorem checkedBatch735 :
    (decide (fastSearch 0 10 [0, 6, 3, 2, 1, 4, 7, 5] = out735) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 6, 3, 4, 1, 7, 5] = out736) = true) ∧
    (decide (fastSearch 0 10 [6, 3, 2, 0, 4, 1, 7, 5] = out737) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 2, 6, 1, 7, 4, 5] = out738) = true) ∧
    (decide (fastSearch 0 10 [0, 2, 6, 3, 1, 7, 4, 5] = out739) = true) := by decide +kernel

theorem checked735 : fastSearch 0 10 [0, 6, 3, 2, 1, 4, 7, 5] = out735 :=
  of_decide_eq_true checkedBatch735.1

theorem checked736 : fastSearch 0 10 [0, 2, 6, 3, 4, 1, 7, 5] = out736 :=
  of_decide_eq_true checkedBatch735.2.1

theorem checked737 : fastSearch 0 10 [6, 3, 2, 0, 4, 1, 7, 5] = out737 :=
  of_decide_eq_true checkedBatch735.2.2.1

theorem checked738 : fastSearch 0 10 [0, 3, 2, 6, 1, 7, 4, 5] = out738 :=
  of_decide_eq_true checkedBatch735.2.2.2.1

theorem checked739 : fastSearch 0 10 [0, 2, 6, 3, 1, 7, 4, 5] = out739 :=
  of_decide_eq_true checkedBatch735.2.2.2.2

end MarkedDeterminantCoverage0
