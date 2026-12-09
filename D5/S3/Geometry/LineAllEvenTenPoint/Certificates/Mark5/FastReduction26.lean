/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction26
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction26.checked520
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out520 : List Schedule := []

def out521 : List Schedule := []

def out522 : List Schedule := []

def out523 : List Schedule := []

def out524 : List Schedule := []

private theorem checkedBatch520 :
    (decide (fastSearch 5 11 [0, 2, 1, 4, 7, 5, 6, 3] = out520) = true) ∧
    (decide (fastSearch 5 11 [0, 1, 4, 2, 7, 5, 6, 3] = out521) = true) ∧
    (decide (fastSearch 5 11 [0, 1, 2, 7, 4, 5, 6, 3] = out522) = true) ∧
    (decide (fastSearch 5 11 [2, 1, 0, 7, 4, 5, 6, 3] = out523) = true) ∧
    (decide (fastSearch 5 11 [1, 0, 7, 4, 2, 5, 6, 3] = out524) = true) := by decide +kernel

theorem checked520 : fastSearch 5 11 [0, 2, 1, 4, 7, 5, 6, 3] = out520 :=
  of_decide_eq_true checkedBatch520.1

theorem checked521 : fastSearch 5 11 [0, 1, 4, 2, 7, 5, 6, 3] = out521 :=
  of_decide_eq_true checkedBatch520.2.1

theorem checked522 : fastSearch 5 11 [0, 1, 2, 7, 4, 5, 6, 3] = out522 :=
  of_decide_eq_true checkedBatch520.2.2.1

theorem checked523 : fastSearch 5 11 [2, 1, 0, 7, 4, 5, 6, 3] = out523 :=
  of_decide_eq_true checkedBatch520.2.2.2.1

theorem checked524 : fastSearch 5 11 [1, 0, 7, 4, 2, 5, 6, 3] = out524 :=
  of_decide_eq_true checkedBatch520.2.2.2.2

def out526 : List Schedule := []

def out527 : List Schedule := []

def out528 : List Schedule := []

def out529 : List Schedule := []

private theorem checkedBatch525 :
    (decide (fastNext 5 [0, 1, 2, 4, 7, 5, 3, 6] = [[[0, 1, 2], [4], [7], [5], [3], [6]],
      [[0, 1], [2, 4], [7], [5], [3], [6]],
      [[0], [1, 2, 4], [7], [5], [3], [6]],
      [[0, 1], [2], [4, 7], [5], [3], [6]],
      [[0], [1, 2], [4, 7], [5], [3], [6]],
      [[0], [1], [2, 4, 7], [5], [3], [6]],
      [[0, 1, 2, 4, 7], [5], [3], [6]],
      [[0, 1], [2], [4], [7], [5], [3, 6]],
      [[0], [1, 2], [4], [7], [5], [3, 6]],
      [[0], [1], [2, 4], [7], [5], [3, 6]],
      [[0], [1], [2], [4, 7], [5], [3, 6]],
      [[0, 1, 2], [4, 7], [5], [3, 6]],
      [[0, 1], [2, 4, 7], [5], [3, 6]]]) = true) ∧
    (decide (fastSearch 5 12 [2, 1, 0, 4, 7, 5, 3, 6] = out526) = true) ∧
    (decide (fastSearch 5 11 [1, 4, 0, 7, 2, 5, 3, 6] = out527) = true) ∧
    (decide (fastSearch 5 11 [1, 4, 0, 2, 7, 5, 6, 3] = out528) = true) ∧
    (decide (fastSearch 5 11 [1, 0, 4, 7, 2, 5, 6, 3] = out529) = true) := by decide +kernel

theorem next525 : fastNext 5 [0, 1, 2, 4, 7, 5, 3, 6] = [[[0, 1, 2], [4], [7], [5], [3], [6]], [[0, 1], [2, 4], [7], [5], [3], [6]], [[0], [1, 2, 4], [7], [5], [3], [6]], [[0, 1], [2], [4, 7], [5], [3], [6]], [[0], [1, 2], [4, 7], [5], [3], [6]], [[0], [1], [2, 4, 7], [5], [3], [6]], [[0, 1, 2, 4, 7], [5], [3], [6]], [[0, 1], [2], [4], [7], [5], [3, 6]], [[0], [1, 2], [4], [7], [5], [3, 6]], [[0], [1], [2, 4], [7], [5], [3, 6]], [[0], [1], [2], [4, 7], [5], [3, 6]], [[0, 1, 2], [4, 7], [5], [3, 6]], [[0, 1], [2, 4, 7], [5], [3, 6]]] :=
  of_decide_eq_true checkedBatch525.1

theorem checked526 : fastSearch 5 12 [2, 1, 0, 4, 7, 5, 3, 6] = out526 :=
  of_decide_eq_true checkedBatch525.2.1

theorem checked527 : fastSearch 5 11 [1, 4, 0, 7, 2, 5, 3, 6] = out527 :=
  of_decide_eq_true checkedBatch525.2.2.1

theorem checked528 : fastSearch 5 11 [1, 4, 0, 2, 7, 5, 6, 3] = out528 :=
  of_decide_eq_true checkedBatch525.2.2.2.1

theorem checked529 : fastSearch 5 11 [1, 0, 4, 7, 2, 5, 6, 3] = out529 :=
  of_decide_eq_true checkedBatch525.2.2.2.2

def out531 : List Schedule := []

def out532 : List Schedule := []

def out534 : List Schedule := []

private theorem checkedBatch530 :
    (decide (fastNext 5 [1, 0, 4, 2, 7, 5, 3, 6] = [[[1], [0, 4], [2, 7], [5], [3], [6]],
      [[1], [0, 4], [2], [7], [5], [3, 6]],
      [[1], [0], [4], [2, 7], [5], [3, 6]]]) = true) ∧
    (decide (fastSearch 5 12 [0, 4, 2, 1, 7, 5, 3, 6] = out531) = true) ∧
    (decide (fastSearch 5 12 [4, 2, 1, 0, 7, 5, 3, 6] = out532) = true) ∧
    (decide (fastNext 5 [0, 1, 2, 4, 3, 5, 7, 6] = [[[0, 1, 2], [4], [3], [5], [7], [6]],
      [[0, 1], [2, 4], [3], [5], [7], [6]],
      [[0], [1, 2, 4], [3], [5], [7], [6]],
      [[0, 1, 2], [4], [3, 5], [7], [6]],
      [[0], [1, 2, 4], [3, 5], [7], [6]],
      [[0, 1, 2, 4], [3, 5], [7], [6]],
      [[0, 1, 2], [4], [3], [5, 7], [6]],
      [[0], [1, 2, 4], [3], [5, 7], [6]],
      [[0, 1, 2, 4], [3], [5, 7], [6]],
      [[0], [1], [2], [4], [3, 5, 7], [6]],
      [[0, 1, 2], [4], [3, 5, 7], [6]],
      [[0, 1], [2, 4], [3, 5, 7], [6]],
      [[0], [1, 2, 4], [3, 5, 7], [6]],
      [[0, 1, 2, 4], [3, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 5 13 [2, 1, 0, 4, 3, 5, 7, 6] = out534) = true) := by decide +kernel

theorem next530 : fastNext 5 [1, 0, 4, 2, 7, 5, 3, 6] = [[[1], [0, 4], [2, 7], [5], [3], [6]], [[1], [0, 4], [2], [7], [5], [3, 6]], [[1], [0], [4], [2, 7], [5], [3, 6]]] :=
  of_decide_eq_true checkedBatch530.1

theorem checked531 : fastSearch 5 12 [0, 4, 2, 1, 7, 5, 3, 6] = out531 :=
  of_decide_eq_true checkedBatch530.2.1

theorem checked532 : fastSearch 5 12 [4, 2, 1, 0, 7, 5, 3, 6] = out532 :=
  of_decide_eq_true checkedBatch530.2.2.1

theorem next533 : fastNext 5 [0, 1, 2, 4, 3, 5, 7, 6] = [[[0, 1, 2], [4], [3], [5], [7], [6]], [[0, 1], [2, 4], [3], [5], [7], [6]], [[0], [1, 2, 4], [3], [5], [7], [6]], [[0, 1, 2], [4], [3, 5], [7], [6]], [[0], [1, 2, 4], [3, 5], [7], [6]], [[0, 1, 2, 4], [3, 5], [7], [6]], [[0, 1, 2], [4], [3], [5, 7], [6]], [[0], [1, 2, 4], [3], [5, 7], [6]], [[0, 1, 2, 4], [3], [5, 7], [6]], [[0], [1], [2], [4], [3, 5, 7], [6]], [[0, 1, 2], [4], [3, 5, 7], [6]], [[0, 1], [2, 4], [3, 5, 7], [6]], [[0], [1, 2, 4], [3, 5, 7], [6]], [[0, 1, 2, 4], [3, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch530.2.2.2.1

theorem checked534 : fastSearch 5 13 [2, 1, 0, 4, 3, 5, 7, 6] = out534 :=
  of_decide_eq_true checkedBatch530.2.2.2.2

def out535 : List Schedule := []

def out536 : List Schedule := []

def out537 : List Schedule := []

def out538 : List Schedule := []

def out539 : List Schedule := []

private theorem checkedBatch535 :
    (decide (fastSearch 5 13 [1, 0, 4, 3, 2, 5, 7, 6] = out535) = true) ∧
    (decide (fastSearch 5 11 [3, 1, 2, 0, 5, 7, 4, 6] = out536) = true) ∧
    (decide (fastSearch 5 11 [1, 3, 0, 7, 5, 2, 4, 6] = out537) = true) ∧
    (decide (fastSearch 5 11 [3, 1, 7, 5, 2, 0, 4, 6] = out538) = true) ∧
    (decide (fastSearch 5 11 [3, 1, 0, 2, 5, 7, 6, 4] = out539) = true) := by decide +kernel

theorem checked535 : fastSearch 5 13 [1, 0, 4, 3, 2, 5, 7, 6] = out535 :=
  of_decide_eq_true checkedBatch535.1

theorem checked536 : fastSearch 5 11 [3, 1, 2, 0, 5, 7, 4, 6] = out536 :=
  of_decide_eq_true checkedBatch535.2.1

theorem checked537 : fastSearch 5 11 [1, 3, 0, 7, 5, 2, 4, 6] = out537 :=
  of_decide_eq_true checkedBatch535.2.2.1

theorem checked538 : fastSearch 5 11 [3, 1, 7, 5, 2, 0, 4, 6] = out538 :=
  of_decide_eq_true checkedBatch535.2.2.2.1

theorem checked539 : fastSearch 5 11 [3, 1, 0, 2, 5, 7, 6, 4] = out539 :=
  of_decide_eq_true checkedBatch535.2.2.2.2

end MarkedDeterminantCoverage5
