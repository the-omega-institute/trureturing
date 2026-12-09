/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction26
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction26.checked520
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out520 : List Schedule := []

def out521 : List Schedule := []

def out523 : List Schedule := []

def out524 : List Schedule := []

private theorem checkedBatch520 :
    (decide (fastSearch 7 10 [2, 4, 6, 3, 1, 0, 7, 5] = out520) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 6, 3, 1, 0, 7, 5] = out521) = true) ∧
    (decide (fastNext 7 [2, 4, 0, 1, 3, 6, 5, 7] = [[[2, 4], [0, 1], [3], [6], [5], [7]],
      [[2, 4], [0], [1, 3], [6], [5], [7]],
      [[2], [4], [0, 1, 3], [6], [5], [7]],
      [[2, 4], [0], [1], [3, 6], [5], [7]],
      [[2], [4], [0, 1], [3, 6], [5], [7]],
      [[2], [4], [0], [1, 3, 6], [5], [7]],
      [[2], [4], [0, 1, 3], [6], [5, 7]],
      [[2, 4], [0, 1], [3, 6], [5, 7]],
      [[2], [4], [0], [1, 3, 6], [5, 7]],
      [[2], [4], [0, 1, 3, 6], [5, 7]],
      [[2, 4], [0, 1, 3, 6], [5, 7]]]) = true) ∧
    (decide (fastSearch 7 9 [4, 2, 3, 0, 6, 1, 5, 7] = out523) = true) ∧
    (decide (fastSearch 7 9 [4, 2, 0, 6, 3, 1, 5, 7] = out524) = true) := by decide +kernel

theorem checked520 : fastSearch 7 10 [2, 4, 6, 3, 1, 0, 7, 5] = out520 :=
  of_decide_eq_true checkedBatch520.1

theorem checked521 : fastSearch 7 10 [4, 2, 6, 3, 1, 0, 7, 5] = out521 :=
  of_decide_eq_true checkedBatch520.2.1

theorem next522 : fastNext 7 [2, 4, 0, 1, 3, 6, 5, 7] = [[[2, 4], [0, 1], [3], [6], [5], [7]], [[2, 4], [0], [1, 3], [6], [5], [7]], [[2], [4], [0, 1, 3], [6], [5], [7]], [[2, 4], [0], [1], [3, 6], [5], [7]], [[2], [4], [0, 1], [3, 6], [5], [7]], [[2], [4], [0], [1, 3, 6], [5], [7]], [[2], [4], [0, 1, 3], [6], [5, 7]], [[2, 4], [0, 1], [3, 6], [5, 7]], [[2], [4], [0], [1, 3, 6], [5, 7]], [[2], [4], [0, 1, 3, 6], [5, 7]], [[2, 4], [0, 1, 3, 6], [5, 7]]] :=
  of_decide_eq_true checkedBatch520.2.2.1

theorem checked523 : fastSearch 7 9 [4, 2, 3, 0, 6, 1, 5, 7] = out523 :=
  of_decide_eq_true checkedBatch520.2.2.2.1

theorem checked524 : fastSearch 7 9 [4, 2, 0, 6, 3, 1, 5, 7] = out524 :=
  of_decide_eq_true checkedBatch520.2.2.2.2

def out525 : List Schedule := []

def out526 : List Schedule := []

def out527 : List Schedule := []

def out528 : List Schedule := []

def out529 : List Schedule := []

private theorem checkedBatch525 :
    (decide (fastSearch 7 9 [2, 4, 6, 3, 0, 1, 5, 7] = out525) = true) ∧
    (decide (fastSearch 7 9 [4, 2, 0, 3, 6, 5, 1, 7] = out526) = true) ∧
    (decide (fastSearch 7 9 [2, 4, 3, 0, 6, 5, 1, 7] = out527) = true) ∧
    (decide (fastSearch 7 9 [2, 4, 0, 6, 3, 5, 1, 7] = out528) = true) ∧
    (decide (fastSearch 7 9 [4, 2, 6, 3, 0, 5, 1, 7] = out529) = true) := by decide +kernel

theorem checked525 : fastSearch 7 9 [2, 4, 6, 3, 0, 1, 5, 7] = out525 :=
  of_decide_eq_true checkedBatch525.1

theorem checked526 : fastSearch 7 9 [4, 2, 0, 3, 6, 5, 1, 7] = out526 :=
  of_decide_eq_true checkedBatch525.2.1

theorem checked527 : fastSearch 7 9 [2, 4, 3, 0, 6, 5, 1, 7] = out527 :=
  of_decide_eq_true checkedBatch525.2.2.1

theorem checked528 : fastSearch 7 9 [2, 4, 0, 6, 3, 5, 1, 7] = out528 :=
  of_decide_eq_true checkedBatch525.2.2.2.1

theorem checked529 : fastSearch 7 9 [4, 2, 6, 3, 0, 5, 1, 7] = out529 :=
  of_decide_eq_true checkedBatch525.2.2.2.2

def out530 : List Schedule := []

def out531 : List Schedule := []

def out532 : List Schedule := []

def out533 : List Schedule := []

def out534 : List Schedule := []

private theorem checkedBatch530 :
    (decide (fastSearch 7 9 [2, 4, 6, 3, 0, 1, 7, 5] = out530) = true) ∧
    (decide (fastSearch 7 9 [4, 2, 3, 0, 6, 7, 5, 1] = out531) = true) ∧
    (decide (fastSearch 7 9 [4, 2, 0, 6, 3, 7, 5, 1] = out532) = true) ∧
    (decide (fastSearch 7 9 [2, 4, 6, 3, 0, 7, 5, 1] = out533) = true) ∧
    (decide (fastSearch 7 9 [4, 2, 6, 3, 0, 7, 5, 1] = out534) = true) := by decide +kernel

theorem checked530 : fastSearch 7 9 [2, 4, 6, 3, 0, 1, 7, 5] = out530 :=
  of_decide_eq_true checkedBatch530.1

theorem checked531 : fastSearch 7 9 [4, 2, 3, 0, 6, 7, 5, 1] = out531 :=
  of_decide_eq_true checkedBatch530.2.1

theorem checked532 : fastSearch 7 9 [4, 2, 0, 6, 3, 7, 5, 1] = out532 :=
  of_decide_eq_true checkedBatch530.2.2.1

theorem checked533 : fastSearch 7 9 [2, 4, 6, 3, 0, 7, 5, 1] = out533 :=
  of_decide_eq_true checkedBatch530.2.2.2.1

theorem checked534 : fastSearch 7 9 [4, 2, 6, 3, 0, 7, 5, 1] = out534 :=
  of_decide_eq_true checkedBatch530.2.2.2.2

def out537 : List Schedule := []

def out538 : List Schedule := []

def out539 : List Schedule := []

private theorem checkedBatch535 :
    (decide (fastNext 7 [2, 4, 0, 3, 6, 1, 5, 7] = [[[2, 4], [0, 3], [6], [1], [5], [7]],
      [[2, 4], [0], [3, 6], [1], [5], [7]],
      [[2], [4], [0, 3, 6], [1], [5], [7]],
      [[2, 4], [0], [3], [6], [1, 5], [7]],
      [[2], [4], [0, 3], [6], [1, 5], [7]],
      [[2], [4], [0], [3, 6], [1, 5], [7]],
      [[2, 4], [0, 3, 6], [1, 5], [7]],
      [[2], [4], [0, 3, 6], [1], [5, 7]],
      [[2, 4], [0, 3], [6], [1, 5, 7]],
      [[2, 4], [0], [3, 6], [1, 5, 7]],
      [[2], [4], [0, 3, 6], [1, 5, 7]],
      [[2, 4], [0, 3, 6], [1, 5, 7]]]) = true) ∧
    (decide (fastNext 7 [2, 0, 4, 3, 1, 6, 5, 7] = [[[2], [0, 4], [3], [1, 6], [5], [7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 4, 1, 6, 5, 3, 7] = out537) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 4, 5, 3, 1, 7, 6] = out538) = true) ∧
    (decide (fastSearch 7 11 [2, 4, 0, 3, 1, 7, 6, 5] = out539) = true) := by decide +kernel

theorem next535 : fastNext 7 [2, 4, 0, 3, 6, 1, 5, 7] = [[[2, 4], [0, 3], [6], [1], [5], [7]], [[2, 4], [0], [3, 6], [1], [5], [7]], [[2], [4], [0, 3, 6], [1], [5], [7]], [[2, 4], [0], [3], [6], [1, 5], [7]], [[2], [4], [0, 3], [6], [1, 5], [7]], [[2], [4], [0], [3, 6], [1, 5], [7]], [[2, 4], [0, 3, 6], [1, 5], [7]], [[2], [4], [0, 3, 6], [1], [5, 7]], [[2, 4], [0, 3], [6], [1, 5, 7]], [[2, 4], [0], [3, 6], [1, 5, 7]], [[2], [4], [0, 3, 6], [1, 5, 7]], [[2, 4], [0, 3, 6], [1, 5, 7]]] :=
  of_decide_eq_true checkedBatch535.1

theorem next536 : fastNext 7 [2, 0, 4, 3, 1, 6, 5, 7] = [[[2], [0, 4], [3], [1, 6], [5], [7]]] :=
  of_decide_eq_true checkedBatch535.2.1

theorem checked537 : fastSearch 7 11 [2, 0, 4, 1, 6, 5, 3, 7] = out537 :=
  of_decide_eq_true checkedBatch535.2.2.1

theorem checked538 : fastSearch 7 11 [2, 0, 4, 5, 3, 1, 7, 6] = out538 :=
  of_decide_eq_true checkedBatch535.2.2.2.1

theorem checked539 : fastSearch 7 11 [2, 4, 0, 3, 1, 7, 6, 5] = out539 :=
  of_decide_eq_true checkedBatch535.2.2.2.2

end MarkedDeterminantCoverage7
