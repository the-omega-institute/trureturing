/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction26
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction26.checked520
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out520 : List Schedule := []

def out521 : List Schedule := []

def out522 : List Schedule := []

def out523 : List Schedule := []

def out524 : List Schedule := []

private theorem checkedBatch520 :
    (decide (fastSearch 2 10 [0, 5, 2, 7, 3, 1, 4, 6] = out520) = true) ∧
    (decide (fastSearch 2 10 [5, 0, 2, 1, 3, 7, 6, 4] = out521) = true) ∧
    (decide (fastSearch 2 10 [0, 5, 2, 3, 1, 7, 6, 4] = out522) = true) ∧
    (decide (fastSearch 2 10 [0, 5, 2, 1, 7, 3, 6, 4] = out523) = true) ∧
    (decide (fastSearch 2 10 [5, 0, 2, 7, 3, 1, 6, 4] = out524) = true) := by decide +kernel

theorem checked520 : fastSearch 2 10 [0, 5, 2, 7, 3, 1, 4, 6] = out520 :=
  of_decide_eq_true checkedBatch520.1

theorem checked521 : fastSearch 2 10 [5, 0, 2, 1, 3, 7, 6, 4] = out521 :=
  of_decide_eq_true checkedBatch520.2.1

theorem checked522 : fastSearch 2 10 [0, 5, 2, 3, 1, 7, 6, 4] = out522 :=
  of_decide_eq_true checkedBatch520.2.2.1

theorem checked523 : fastSearch 2 10 [0, 5, 2, 1, 7, 3, 6, 4] = out523 :=
  of_decide_eq_true checkedBatch520.2.2.2.1

theorem checked524 : fastSearch 2 10 [5, 0, 2, 7, 3, 1, 6, 4] = out524 :=
  of_decide_eq_true checkedBatch520.2.2.2.2

def out526 : List Schedule := []

def out527 : List Schedule := []

def out528 : List Schedule := []

def out529 : List Schedule := []

private theorem checkedBatch525 :
    (decide (fastNext 2 [0, 5, 2, 1, 3, 7, 4, 6] = [[[0, 5], [2], [1, 3], [7], [4], [6]],
      [[0, 5], [2], [1], [3, 7], [4], [6]],
      [[0], [5], [2], [1, 3, 7], [4], [6]],
      [[0, 5], [2], [1], [3], [7], [4, 6]],
      [[0], [5], [2], [1, 3], [7], [4, 6]],
      [[0], [5], [2], [1], [3, 7], [4, 6]],
      [[0, 5], [2], [1, 3, 7], [4, 6]]]) = true) ∧
    (decide (fastSearch 2 9 [5, 1, 2, 7, 0, 3, 4, 6] = out526) = true) ∧
    (decide (fastSearch 2 9 [5, 1, 2, 0, 7, 4, 3, 6] = out527) = true) ∧
    (decide (fastSearch 2 9 [1, 5, 2, 7, 0, 4, 3, 6] = out528) = true) ∧
    (decide (fastSearch 2 9 [5, 1, 2, 0, 7, 3, 6, 4] = out529) = true) := by decide +kernel

theorem next525 : fastNext 2 [0, 5, 2, 1, 3, 7, 4, 6] = [[[0, 5], [2], [1, 3], [7], [4], [6]], [[0, 5], [2], [1], [3, 7], [4], [6]], [[0], [5], [2], [1, 3, 7], [4], [6]], [[0, 5], [2], [1], [3], [7], [4, 6]], [[0], [5], [2], [1, 3], [7], [4, 6]], [[0], [5], [2], [1], [3, 7], [4, 6]], [[0, 5], [2], [1, 3, 7], [4, 6]]] :=
  of_decide_eq_true checkedBatch525.1

theorem checked526 : fastSearch 2 9 [5, 1, 2, 7, 0, 3, 4, 6] = out526 :=
  of_decide_eq_true checkedBatch525.2.1

theorem checked527 : fastSearch 2 9 [5, 1, 2, 0, 7, 4, 3, 6] = out527 :=
  of_decide_eq_true checkedBatch525.2.2.1

theorem checked528 : fastSearch 2 9 [1, 5, 2, 7, 0, 4, 3, 6] = out528 :=
  of_decide_eq_true checkedBatch525.2.2.2.1

theorem checked529 : fastSearch 2 9 [5, 1, 2, 0, 7, 3, 6, 4] = out529 :=
  of_decide_eq_true checkedBatch525.2.2.2.2

def out530 : List Schedule := [[[[1], [5], [2, 7], [0, 3, 6], [4]], [[1, 5, 7], [2, 6], [3], [0], [4]], [[7], [5], [1, 6], [2], [3], [0, 4]], [[7], [5, 6], [1, 2, 3, 4], [0]]]]

def out531 : List Schedule := []

def out532 : List Schedule := []

def out534 : List Schedule := []

private theorem checkedBatch530 :
    (decide (fastSearch 2 9 [1, 5, 2, 7, 0, 3, 6, 4] = out530) = true) ∧
    (decide (fastSearch 2 9 [1, 5, 2, 0, 7, 6, 4, 3] = out531) = true) ∧
    (decide (fastSearch 2 9 [5, 1, 2, 7, 0, 6, 4, 3] = out532) = true) ∧
    (decide (fastNext 2 [1, 5, 2, 0, 7, 3, 4, 6] = [[[1, 5], [2], [0, 7], [3], [4], [6]],
      [[1, 5], [2], [0], [7], [3, 4], [6]],
      [[1], [5], [2], [0, 7], [3, 4], [6]],
      [[1, 5], [2], [0], [7], [3], [4, 6]],
      [[1], [5], [2], [0, 7], [3], [4, 6]],
      [[1], [5], [2], [0], [7], [3, 4, 6]],
      [[1, 5], [2], [0, 7], [3, 4, 6]]]) = true) ∧
    (decide (fastSearch 2 10 [1, 0, 2, 7, 5, 4, 3, 6] = out534) = true) := by decide +kernel

theorem checked530 : fastSearch 2 9 [1, 5, 2, 7, 0, 3, 6, 4] = out530 :=
  of_decide_eq_true checkedBatch530.1

theorem checked531 : fastSearch 2 9 [1, 5, 2, 0, 7, 6, 4, 3] = out531 :=
  of_decide_eq_true checkedBatch530.2.1

theorem checked532 : fastSearch 2 9 [5, 1, 2, 7, 0, 6, 4, 3] = out532 :=
  of_decide_eq_true checkedBatch530.2.2.1

theorem next533 : fastNext 2 [1, 5, 2, 0, 7, 3, 4, 6] = [[[1, 5], [2], [0, 7], [3], [4], [6]], [[1, 5], [2], [0], [7], [3, 4], [6]], [[1], [5], [2], [0, 7], [3, 4], [6]], [[1, 5], [2], [0], [7], [3], [4, 6]], [[1], [5], [2], [0, 7], [3], [4, 6]], [[1], [5], [2], [0], [7], [3, 4, 6]], [[1, 5], [2], [0, 7], [3, 4, 6]]] :=
  of_decide_eq_true checkedBatch530.2.2.2.1

theorem checked534 : fastSearch 2 10 [1, 0, 2, 7, 5, 4, 3, 6] = out534 :=
  of_decide_eq_true checkedBatch530.2.2.2.2

def out535 : List Schedule := []

def out536 : List Schedule := []

def out537 : List Schedule := []

def out538 : List Schedule := []

def out539 : List Schedule := []

private theorem checkedBatch535 :
    (decide (fastSearch 2 10 [1, 7, 5, 2, 0, 4, 3, 6] = out535) = true) ∧
    (decide (fastSearch 2 10 [1, 0, 2, 7, 5, 3, 6, 4] = out536) = true) ∧
    (decide (fastSearch 2 10 [1, 7, 5, 2, 0, 3, 6, 4] = out537) = true) ∧
    (decide (fastSearch 2 10 [1, 0, 2, 5, 7, 6, 4, 3] = out538) = true) ∧
    (decide (fastSearch 2 10 [1, 2, 0, 5, 7, 6, 4, 3] = out539) = true) := by decide +kernel

theorem checked535 : fastSearch 2 10 [1, 7, 5, 2, 0, 4, 3, 6] = out535 :=
  of_decide_eq_true checkedBatch535.1

theorem checked536 : fastSearch 2 10 [1, 0, 2, 7, 5, 3, 6, 4] = out536 :=
  of_decide_eq_true checkedBatch535.2.1

theorem checked537 : fastSearch 2 10 [1, 7, 5, 2, 0, 3, 6, 4] = out537 :=
  of_decide_eq_true checkedBatch535.2.2.1

theorem checked538 : fastSearch 2 10 [1, 0, 2, 5, 7, 6, 4, 3] = out538 :=
  of_decide_eq_true checkedBatch535.2.2.2.1

theorem checked539 : fastSearch 2 10 [1, 2, 0, 5, 7, 6, 4, 3] = out539 :=
  of_decide_eq_true checkedBatch535.2.2.2.2

end MarkedDeterminantCoverage2
