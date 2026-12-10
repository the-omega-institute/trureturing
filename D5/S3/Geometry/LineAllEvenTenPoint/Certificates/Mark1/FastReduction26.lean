/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction26
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction26.checked520
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out520 : List Schedule := []

def out522 : List Schedule := []

def out524 : List Schedule := []

private theorem checkedBatch520 :
    (decide (fastSearch 1 10 [5, 4, 1, 0, 7, 2, 6, 3] = out520) = true) ∧
    (decide (fastNext 1 [0, 1, 4, 5, 2, 7, 3, 6] = [[[0, 1, 4], [5], [2], [7], [3], [6]],
      [[0], [1], [4, 5], [2, 7], [3], [6]],
      [[0, 1, 4, 5], [2, 7], [3], [6]],
      [[0], [1], [4, 5], [2], [7], [3, 6]],
      [[0, 1, 4, 5], [2], [7], [3, 6]],
      [[0], [1], [4], [5], [2, 7], [3, 6]],
      [[0, 1, 4], [5], [2, 7], [3, 6]],
      [[0, 1], [4, 5], [2, 7], [3, 6]],
      [[0], [1, 4, 5], [2, 7], [3, 6]],
      [[0, 1, 4, 5], [2, 7], [3, 6]]]) = true) ∧
    (decide (fastSearch 1 11 [4, 1, 0, 5, 2, 7, 3, 6] = out522) = true) ∧
    (decide (fastNext 1 [0, 1, 4, 2, 5, 3, 7, 6] = [[[0, 1, 4], [2], [5], [3], [7], [6]],
      [[0], [1], [4], [2, 5], [3, 7], [6]],
      [[0, 1, 4], [2, 5], [3, 7], [6]]]) = true) ∧
    (decide (fastSearch 1 12 [4, 2, 1, 0, 5, 3, 7, 6] = out524) = true) := by decide +kernel

theorem checked520 : fastSearch 1 10 [5, 4, 1, 0, 7, 2, 6, 3] = out520 :=
  of_decide_eq_true checkedBatch520.1

theorem next521 : fastNext 1 [0, 1, 4, 5, 2, 7, 3, 6] = [[[0, 1, 4], [5], [2], [7], [3], [6]], [[0], [1], [4, 5], [2, 7], [3], [6]], [[0, 1, 4, 5], [2, 7], [3], [6]], [[0], [1], [4, 5], [2], [7], [3, 6]], [[0, 1, 4, 5], [2], [7], [3, 6]], [[0], [1], [4], [5], [2, 7], [3, 6]], [[0, 1, 4], [5], [2, 7], [3, 6]], [[0, 1], [4, 5], [2, 7], [3, 6]], [[0], [1, 4, 5], [2, 7], [3, 6]], [[0, 1, 4, 5], [2, 7], [3, 6]]] :=
  of_decide_eq_true checkedBatch520.2.1

theorem checked522 : fastSearch 1 11 [4, 1, 0, 5, 2, 7, 3, 6] = out522 :=
  of_decide_eq_true checkedBatch520.2.2.1

theorem next523 : fastNext 1 [0, 1, 4, 2, 5, 3, 7, 6] = [[[0, 1, 4], [2], [5], [3], [7], [6]], [[0], [1], [4], [2, 5], [3, 7], [6]], [[0, 1, 4], [2, 5], [3, 7], [6]]] :=
  of_decide_eq_true checkedBatch520.2.2.2.1

theorem checked524 : fastSearch 1 12 [4, 2, 1, 0, 5, 3, 7, 6] = out524 :=
  of_decide_eq_true checkedBatch520.2.2.2.2

def out525 : List Schedule := []

def out526 : List Schedule := []

def out527 : List Schedule := []

def out528 : List Schedule := []

def out529 : List Schedule := []

private theorem checkedBatch525 :
    (decide (fastSearch 1 11 [4, 1, 0, 2, 3, 7, 5, 6] = out525) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 4, 7, 3, 2, 5, 6] = out526) = true) ∧
    (decide (fastSearch 1 10 [1, 7, 4, 0, 3, 2, 5, 6] = out527) = true) ∧
    (decide (fastSearch 1 10 [1, 4, 0, 7, 3, 5, 2, 6] = out528) = true) ∧
    (decide (fastSearch 1 10 [1, 0, 7, 4, 3, 5, 2, 6] = out529) = true) := by decide +kernel

theorem checked525 : fastSearch 1 11 [4, 1, 0, 2, 3, 7, 5, 6] = out525 :=
  of_decide_eq_true checkedBatch525.1

theorem checked526 : fastSearch 1 11 [0, 1, 4, 7, 3, 2, 5, 6] = out526 :=
  of_decide_eq_true checkedBatch525.2.1

theorem checked527 : fastSearch 1 10 [1, 7, 4, 0, 3, 2, 5, 6] = out527 :=
  of_decide_eq_true checkedBatch525.2.2.1

theorem checked528 : fastSearch 1 10 [1, 4, 0, 7, 3, 5, 2, 6] = out528 :=
  of_decide_eq_true checkedBatch525.2.2.2.1

theorem checked529 : fastSearch 1 10 [1, 0, 7, 4, 3, 5, 2, 6] = out529 :=
  of_decide_eq_true checkedBatch525.2.2.2.2

def out530 : List Schedule := []

def out531 : List Schedule := []

def out532 : List Schedule := []

def out533 : List Schedule := []

private theorem checkedBatch530 :
    (decide (fastSearch 1 10 [1, 4, 0, 7, 3, 2, 6, 5] = out530) = true) ∧
    (decide (fastSearch 1 10 [1, 0, 7, 4, 3, 2, 6, 5] = out531) = true) ∧
    (decide (fastSearch 1 10 [1, 0, 4, 7, 3, 6, 5, 2] = out532) = true) ∧
    (decide (fastSearch 1 10 [1, 7, 4, 0, 3, 6, 5, 2] = out533) = true) ∧
    (decide (fastNext 1 [1, 0, 4, 7, 3, 2, 5, 6] = [[[1], [0, 4, 7], [3], [2], [5], [6]],
      [[1], [0, 4], [7], [3], [2, 5], [6]],
      [[1], [0], [4, 7], [3], [2, 5], [6]],
      [[1], [0, 4], [7], [3], [2], [5, 6]],
      [[1], [0], [4, 7], [3], [2], [5, 6]],
      [[1], [0], [4], [7], [3], [2, 5, 6]],
      [[1], [0, 4, 7], [3], [2, 5, 6]]]) = true) := by decide +kernel

theorem checked530 : fastSearch 1 10 [1, 4, 0, 7, 3, 2, 6, 5] = out530 :=
  of_decide_eq_true checkedBatch530.1

theorem checked531 : fastSearch 1 10 [1, 0, 7, 4, 3, 2, 6, 5] = out531 :=
  of_decide_eq_true checkedBatch530.2.1

theorem checked532 : fastSearch 1 10 [1, 0, 4, 7, 3, 6, 5, 2] = out532 :=
  of_decide_eq_true checkedBatch530.2.2.1

theorem checked533 : fastSearch 1 10 [1, 7, 4, 0, 3, 6, 5, 2] = out533 :=
  of_decide_eq_true checkedBatch530.2.2.2.1

theorem next534 : fastNext 1 [1, 0, 4, 7, 3, 2, 5, 6] = [[[1], [0, 4, 7], [3], [2], [5], [6]], [[1], [0, 4], [7], [3], [2, 5], [6]], [[1], [0], [4, 7], [3], [2, 5], [6]], [[1], [0, 4], [7], [3], [2], [5, 6]], [[1], [0], [4, 7], [3], [2], [5, 6]], [[1], [0], [4], [7], [3], [2, 5, 6]], [[1], [0, 4, 7], [3], [2, 5, 6]]] :=
  of_decide_eq_true checkedBatch530.2.2.2.2

def out535 : List Schedule := []

def out536 : List Schedule := []

def out537 : List Schedule := []

def out538 : List Schedule := []

def out539 : List Schedule := []

private theorem checkedBatch535 :
    (decide (fastSearch 1 11 [0, 4, 1, 7, 3, 2, 5, 6] = out535) = true) ∧
    (decide (fastSearch 1 11 [4, 1, 0, 7, 3, 2, 5, 6] = out536) = true) ∧
    (decide (fastSearch 1 11 [0, 1, 4, 2, 7, 3, 6, 5] = out537) = true) ∧
    (decide (fastSearch 1 11 [4, 1, 0, 2, 7, 3, 6, 5] = out538) = true) ∧
    (decide (fastSearch 1 11 [4, 1, 0, 7, 3, 2, 6, 5] = out539) = true) := by decide +kernel

theorem checked535 : fastSearch 1 11 [0, 4, 1, 7, 3, 2, 5, 6] = out535 :=
  of_decide_eq_true checkedBatch535.1

theorem checked536 : fastSearch 1 11 [4, 1, 0, 7, 3, 2, 5, 6] = out536 :=
  of_decide_eq_true checkedBatch535.2.1

theorem checked537 : fastSearch 1 11 [0, 1, 4, 2, 7, 3, 6, 5] = out537 :=
  of_decide_eq_true checkedBatch535.2.2.1

theorem checked538 : fastSearch 1 11 [4, 1, 0, 2, 7, 3, 6, 5] = out538 :=
  of_decide_eq_true checkedBatch535.2.2.2.1

theorem checked539 : fastSearch 1 11 [4, 1, 0, 7, 3, 2, 6, 5] = out539 :=
  of_decide_eq_true checkedBatch535.2.2.2.2

end MarkedDeterminantCoverage1
