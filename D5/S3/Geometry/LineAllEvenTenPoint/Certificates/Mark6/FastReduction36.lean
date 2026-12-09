/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction36
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction36.checked720
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out720 : List Schedule := []

def out721 : List Schedule := []

def out722 : List Schedule := []

def out723 : List Schedule := []

def out724 : List Schedule := []

private theorem checkedBatch720 :
    (decide (fastSearch 6 13 [5, 4, 3, 2, 1, 0, 7, 6] = out720) = true) ∧
    (decide (fastSearch 6 12 [4, 3, 2, 1, 0, 7, 6, 5] = out721) = true) ∧
    (decide (fastSearch 6 12 [1, 0, 2, 3, 7, 4, 6, 5] = out722) = true) ∧
    (decide (fastSearch 6 12 [0, 2, 1, 3, 7, 4, 6, 5] = out723) = true) ∧
    (decide (fastSearch 6 12 [0, 1, 3, 2, 7, 4, 6, 5] = out724) = true) := by decide +kernel

theorem checked720 : fastSearch 6 13 [5, 4, 3, 2, 1, 0, 7, 6] = out720 :=
  of_decide_eq_true checkedBatch720.1

theorem checked721 : fastSearch 6 12 [4, 3, 2, 1, 0, 7, 6, 5] = out721 :=
  of_decide_eq_true checkedBatch720.2.1

theorem checked722 : fastSearch 6 12 [1, 0, 2, 3, 7, 4, 6, 5] = out722 :=
  of_decide_eq_true checkedBatch720.2.2.1

theorem checked723 : fastSearch 6 12 [0, 2, 1, 3, 7, 4, 6, 5] = out723 :=
  of_decide_eq_true checkedBatch720.2.2.2.1

theorem checked724 : fastSearch 6 12 [0, 1, 3, 2, 7, 4, 6, 5] = out724 :=
  of_decide_eq_true checkedBatch720.2.2.2.2

def out725 : List Schedule := []

def out726 : List Schedule := []

def out727 : List Schedule := []

def out728 : List Schedule := []

private theorem checkedBatch725 :
    (decide (fastSearch 6 12 [0, 1, 2, 7, 4, 3, 6, 5] = out725) = true) ∧
    (decide (fastSearch 6 12 [2, 1, 0, 7, 4, 3, 6, 5] = out726) = true) ∧
    (decide (fastSearch 6 12 [0, 7, 4, 3, 2, 1, 6, 5] = out727) = true) ∧
    (decide (fastSearch 6 12 [7, 4, 3, 2, 1, 0, 6, 5] = out728) = true) ∧
    (decide (fastNext 6 [0, 1, 2, 3, 4, 7, 6, 5] = [[[0, 1, 2], [3], [4], [7], [6], [5]],
      [[0, 1], [2, 3], [4], [7], [6], [5]],
      [[0], [1, 2, 3], [4], [7], [6], [5]],
      [[0, 1], [2], [3, 4], [7], [6], [5]],
      [[0], [1, 2], [3, 4], [7], [6], [5]],
      [[0], [1], [2, 3, 4], [7], [6], [5]],
      [[0, 1, 2, 3, 4], [7], [6], [5]],
      [[0, 1], [2], [3], [4, 7], [6], [5]],
      [[0], [1, 2], [3], [4, 7], [6], [5]],
      [[0], [1], [2, 3], [4, 7], [6], [5]],
      [[0], [1], [2], [3, 4, 7], [6], [5]],
      [[0, 1, 2], [3, 4, 7], [6], [5]],
      [[0], [1, 2, 3, 4, 7], [6], [5]],
      [[0, 1, 2, 3, 4, 7], [6], [5]]]) = true) := by decide +kernel

theorem checked725 : fastSearch 6 12 [0, 1, 2, 7, 4, 3, 6, 5] = out725 :=
  of_decide_eq_true checkedBatch725.1

theorem checked726 : fastSearch 6 12 [2, 1, 0, 7, 4, 3, 6, 5] = out726 :=
  of_decide_eq_true checkedBatch725.2.1

theorem checked727 : fastSearch 6 12 [0, 7, 4, 3, 2, 1, 6, 5] = out727 :=
  of_decide_eq_true checkedBatch725.2.2.1

theorem checked728 : fastSearch 6 12 [7, 4, 3, 2, 1, 0, 6, 5] = out728 :=
  of_decide_eq_true checkedBatch725.2.2.2.1

theorem next729 : fastNext 6 [0, 1, 2, 3, 4, 7, 6, 5] = [[[0, 1, 2], [3], [4], [7], [6], [5]], [[0, 1], [2, 3], [4], [7], [6], [5]], [[0], [1, 2, 3], [4], [7], [6], [5]], [[0, 1], [2], [3, 4], [7], [6], [5]], [[0], [1, 2], [3, 4], [7], [6], [5]], [[0], [1], [2, 3, 4], [7], [6], [5]], [[0, 1, 2, 3, 4], [7], [6], [5]], [[0, 1], [2], [3], [4, 7], [6], [5]], [[0], [1, 2], [3], [4, 7], [6], [5]], [[0], [1], [2, 3], [4, 7], [6], [5]], [[0], [1], [2], [3, 4, 7], [6], [5]], [[0, 1, 2], [3, 4, 7], [6], [5]], [[0], [1, 2, 3, 4, 7], [6], [5]], [[0, 1, 2, 3, 4, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch725.2.2.2.2

def out730 : List Schedule := []

def out731 : List Schedule := []

def out732 : List Schedule := []

def out733 : List Schedule := []

def out734 : List Schedule := []

private theorem checkedBatch730 :
    (decide (fastSearch 6 13 [2, 1, 0, 3, 4, 7, 6, 5] = out730) = true) ∧
    (decide (fastSearch 6 13 [1, 0, 3, 2, 4, 7, 6, 5] = out731) = true) ∧
    (decide (fastSearch 6 13 [0, 3, 2, 1, 4, 7, 6, 5] = out732) = true) ∧
    (decide (fastSearch 6 13 [3, 2, 1, 0, 4, 7, 6, 5] = out733) = true) ∧
    (decide (fastSearch 6 13 [1, 0, 2, 4, 3, 7, 6, 5] = out734) = true) := by decide +kernel

theorem checked730 : fastSearch 6 13 [2, 1, 0, 3, 4, 7, 6, 5] = out730 :=
  of_decide_eq_true checkedBatch730.1

theorem checked731 : fastSearch 6 13 [1, 0, 3, 2, 4, 7, 6, 5] = out731 :=
  of_decide_eq_true checkedBatch730.2.1

theorem checked732 : fastSearch 6 13 [0, 3, 2, 1, 4, 7, 6, 5] = out732 :=
  of_decide_eq_true checkedBatch730.2.2.1

theorem checked733 : fastSearch 6 13 [3, 2, 1, 0, 4, 7, 6, 5] = out733 :=
  of_decide_eq_true checkedBatch730.2.2.2.1

theorem checked734 : fastSearch 6 13 [1, 0, 2, 4, 3, 7, 6, 5] = out734 :=
  of_decide_eq_true checkedBatch730.2.2.2.2

def out735 : List Schedule := []

def out736 : List Schedule := []

def out737 : List Schedule := []

def out738 : List Schedule := []

def out739 : List Schedule := []

private theorem checkedBatch735 :
    (decide (fastSearch 6 13 [0, 2, 1, 4, 3, 7, 6, 5] = out735) = true) ∧
    (decide (fastSearch 6 13 [2, 1, 0, 4, 3, 7, 6, 5] = out736) = true) ∧
    (decide (fastSearch 6 13 [0, 1, 4, 3, 2, 7, 6, 5] = out737) = true) ∧
    (decide (fastSearch 6 13 [1, 0, 4, 3, 2, 7, 6, 5] = out738) = true) ∧
    (decide (fastSearch 6 13 [0, 4, 3, 2, 1, 7, 6, 5] = out739) = true) := by decide +kernel

theorem checked735 : fastSearch 6 13 [0, 2, 1, 4, 3, 7, 6, 5] = out735 :=
  of_decide_eq_true checkedBatch735.1

theorem checked736 : fastSearch 6 13 [2, 1, 0, 4, 3, 7, 6, 5] = out736 :=
  of_decide_eq_true checkedBatch735.2.1

theorem checked737 : fastSearch 6 13 [0, 1, 4, 3, 2, 7, 6, 5] = out737 :=
  of_decide_eq_true checkedBatch735.2.2.1

theorem checked738 : fastSearch 6 13 [1, 0, 4, 3, 2, 7, 6, 5] = out738 :=
  of_decide_eq_true checkedBatch735.2.2.2.1

theorem checked739 : fastSearch 6 13 [0, 4, 3, 2, 1, 7, 6, 5] = out739 :=
  of_decide_eq_true checkedBatch735.2.2.2.2

end MarkedDeterminantCoverage6
