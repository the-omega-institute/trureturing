/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction22
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction22.checked440
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out440 : List Schedule := []

def out441 : List Schedule := []

def out443 : List Schedule := []

def out444 : List Schedule := []

private theorem checkedBatch440 :
    (decide (fastSearch 5 11 [2, 0, 3, 1, 7, 5, 4, 6] = out440) = true) ∧
    (decide (fastSearch 5 11 [2, 3, 0, 7, 5, 4, 1, 6] = out441) = true) ∧
    (decide (fastNext 5 [2, 0, 3, 1, 4, 5, 7, 6] = [[[2], [0, 3], [1, 4], [5], [7], [6]],
      [[2], [0], [3], [1], [4, 5, 7], [6]],
      [[2], [0, 3], [1, 4, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 5 11 [4, 2, 0, 3, 1, 5, 7, 6] = out443) = true) ∧
    (decide (fastSearch 5 11 [4, 2, 0, 3, 5, 1, 7, 6] = out444) = true) := by decide +kernel

theorem checked440 : fastSearch 5 11 [2, 0, 3, 1, 7, 5, 4, 6] = out440 :=
  of_decide_eq_true checkedBatch440.1

theorem checked441 : fastSearch 5 11 [2, 3, 0, 7, 5, 4, 1, 6] = out441 :=
  of_decide_eq_true checkedBatch440.2.1

theorem next442 : fastNext 5 [2, 0, 3, 1, 4, 5, 7, 6] = [[[2], [0, 3], [1, 4], [5], [7], [6]], [[2], [0], [3], [1], [4, 5, 7], [6]], [[2], [0, 3], [1, 4, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch440.2.2.1

theorem checked443 : fastSearch 5 11 [4, 2, 0, 3, 1, 5, 7, 6] = out443 :=
  of_decide_eq_true checkedBatch440.2.2.2.1

theorem checked444 : fastSearch 5 11 [4, 2, 0, 3, 5, 1, 7, 6] = out444 :=
  of_decide_eq_true checkedBatch440.2.2.2.2

def out445 : List Schedule := []

def out446 : List Schedule := []

def out447 : List Schedule := []

def out448 : List Schedule := []

def out449 : List Schedule := []

private theorem checkedBatch445 :
    (decide (fastSearch 5 11 [4, 2, 0, 3, 1, 7, 5, 6] = out445) = true) ∧
    (decide (fastSearch 5 10 [4, 2, 0, 3, 7, 5, 1, 6] = out446) = true) ∧
    (decide (fastSearch 5 10 [2, 0, 4, 7, 3, 5, 1, 6] = out447) = true) ∧
    (decide (fastSearch 5 10 [0, 4, 2, 7, 3, 5, 1, 6] = out448) = true) ∧
    (decide (fastSearch 5 10 [2, 0, 4, 3, 7, 5, 6, 1] = out449) = true) := by decide +kernel

theorem checked445 : fastSearch 5 11 [4, 2, 0, 3, 1, 7, 5, 6] = out445 :=
  of_decide_eq_true checkedBatch445.1

theorem checked446 : fastSearch 5 10 [4, 2, 0, 3, 7, 5, 1, 6] = out446 :=
  of_decide_eq_true checkedBatch445.2.1

theorem checked447 : fastSearch 5 10 [2, 0, 4, 7, 3, 5, 1, 6] = out447 :=
  of_decide_eq_true checkedBatch445.2.2.1

theorem checked448 : fastSearch 5 10 [0, 4, 2, 7, 3, 5, 1, 6] = out448 :=
  of_decide_eq_true checkedBatch445.2.2.2.1

theorem checked449 : fastSearch 5 10 [2, 0, 4, 3, 7, 5, 6, 1] = out449 :=
  of_decide_eq_true checkedBatch445.2.2.2.2

def out450 : List Schedule := []

def out451 : List Schedule := []

def out452 : List Schedule := []

def out454 : List Schedule := []

private theorem checkedBatch450 :
    (decide (fastSearch 5 10 [0, 4, 2, 3, 7, 5, 6, 1] = out450) = true) ∧
    (decide (fastSearch 5 10 [0, 2, 4, 7, 3, 5, 6, 1] = out451) = true) ∧
    (decide (fastSearch 5 10 [4, 2, 0, 7, 3, 5, 6, 1] = out452) = true) ∧
    (decide (fastNext 5 [0, 2, 4, 3, 7, 5, 1, 6] = [[[0, 2, 4], [3], [7], [5], [1], [6]],
      [[0, 2], [4], [3, 7], [5], [1], [6]],
      [[0], [2, 4], [3, 7], [5], [1], [6]],
      [[0, 2], [4], [3], [7], [5], [1, 6]],
      [[0], [2, 4], [3], [7], [5], [1, 6]],
      [[0], [2], [4], [3, 7], [5], [1, 6]],
      [[0, 2, 4], [3, 7], [5], [1, 6]]]) = true) ∧
    (decide (fastSearch 5 11 [4, 2, 0, 3, 7, 5, 1, 6] = out454) = true) := by decide +kernel

theorem checked450 : fastSearch 5 10 [0, 4, 2, 3, 7, 5, 6, 1] = out450 :=
  of_decide_eq_true checkedBatch450.1

theorem checked451 : fastSearch 5 10 [0, 2, 4, 7, 3, 5, 6, 1] = out451 :=
  of_decide_eq_true checkedBatch450.2.1

theorem checked452 : fastSearch 5 10 [4, 2, 0, 7, 3, 5, 6, 1] = out452 :=
  of_decide_eq_true checkedBatch450.2.2.1

theorem next453 : fastNext 5 [0, 2, 4, 3, 7, 5, 1, 6] = [[[0, 2, 4], [3], [7], [5], [1], [6]], [[0, 2], [4], [3, 7], [5], [1], [6]], [[0], [2, 4], [3, 7], [5], [1], [6]], [[0, 2], [4], [3], [7], [5], [1, 6]], [[0], [2, 4], [3], [7], [5], [1, 6]], [[0], [2], [4], [3, 7], [5], [1, 6]], [[0, 2, 4], [3, 7], [5], [1, 6]]] :=
  of_decide_eq_true checkedBatch450.2.2.2.1

theorem checked454 : fastSearch 5 11 [4, 2, 0, 3, 7, 5, 1, 6] = out454 :=
  of_decide_eq_true checkedBatch450.2.2.2.2

def out456 : List Schedule := []

def out457 : List Schedule := []

def out458 : List Schedule := []

def out459 : List Schedule := []

private theorem checkedBatch455 :
    (decide (fastNext 5 [0, 2, 4, 3, 1, 5, 7, 6] = [[[0, 2, 4], [3], [1], [5], [7], [6]],
      [[0, 2, 4], [3], [1, 5], [7], [6]],
      [[0, 2, 4], [3], [1], [5, 7], [6]],
      [[0], [2], [4], [3], [1, 5, 7], [6]],
      [[0, 2, 4], [3], [1, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 5 12 [2, 0, 5, 4, 3, 1, 7, 6] = out456) = true) ∧
    (decide (fastSearch 5 11 [2, 0, 4, 3, 7, 1, 5, 6] = out457) = true) ∧
    (decide (fastSearch 5 11 [0, 4, 2, 3, 7, 1, 5, 6] = out458) = true) ∧
    (decide (fastSearch 5 11 [4, 2, 0, 3, 1, 7, 6, 5] = out459) = true) := by decide +kernel

theorem next455 : fastNext 5 [0, 2, 4, 3, 1, 5, 7, 6] = [[[0, 2, 4], [3], [1], [5], [7], [6]], [[0, 2, 4], [3], [1, 5], [7], [6]], [[0, 2, 4], [3], [1], [5, 7], [6]], [[0], [2], [4], [3], [1, 5, 7], [6]], [[0, 2, 4], [3], [1, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch455.1

theorem checked456 : fastSearch 5 12 [2, 0, 5, 4, 3, 1, 7, 6] = out456 :=
  of_decide_eq_true checkedBatch455.2.1

theorem checked457 : fastSearch 5 11 [2, 0, 4, 3, 7, 1, 5, 6] = out457 :=
  of_decide_eq_true checkedBatch455.2.2.1

theorem checked458 : fastSearch 5 11 [0, 4, 2, 3, 7, 1, 5, 6] = out458 :=
  of_decide_eq_true checkedBatch455.2.2.2.1

theorem checked459 : fastSearch 5 11 [4, 2, 0, 3, 1, 7, 6, 5] = out459 :=
  of_decide_eq_true checkedBatch455.2.2.2.2

end MarkedDeterminantCoverage5
