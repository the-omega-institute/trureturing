/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction26
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction26.checked520
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out520 : List Schedule := []

def out521 : List Schedule := []

def out522 : List Schedule := []

def out524 : List Schedule := []

private theorem checkedBatch520 :
    (decide (fastSearch 4 9 [3, 1, 0, 6, 4, 7, 5, 2] = out520) = true) ∧
    (decide (fastSearch 4 9 [1, 3, 6, 0, 4, 7, 5, 2] = out521) = true) ∧
    (decide (fastSearch 4 9 [3, 1, 6, 0, 7, 4, 5, 2] = out522) = true) ∧
    (decide (fastNext 4 [1, 3, 0, 6, 4, 7, 2, 5] = [[[1, 3], [0, 6], [4], [7], [2], [5]],
      [[1, 3], [0], [6], [4], [7], [2, 5]],
      [[1], [3], [0, 6], [4], [7], [2, 5]],
      [[1, 3], [0, 6], [4, 7], [2, 5]]]) = true) ∧
    (decide (fastSearch 4 10 [1, 0, 6, 3, 4, 7, 2, 5] = out524) = true) := by decide +kernel

theorem checked520 : fastSearch 4 9 [3, 1, 0, 6, 4, 7, 5, 2] = out520 :=
  of_decide_eq_true checkedBatch520.1

theorem checked521 : fastSearch 4 9 [1, 3, 6, 0, 4, 7, 5, 2] = out521 :=
  of_decide_eq_true checkedBatch520.2.1

theorem checked522 : fastSearch 4 9 [3, 1, 6, 0, 7, 4, 5, 2] = out522 :=
  of_decide_eq_true checkedBatch520.2.2.1

theorem next523 : fastNext 4 [1, 3, 0, 6, 4, 7, 2, 5] = [[[1, 3], [0, 6], [4], [7], [2], [5]], [[1, 3], [0], [6], [4], [7], [2, 5]], [[1], [3], [0, 6], [4], [7], [2, 5]], [[1, 3], [0, 6], [4, 7], [2, 5]]] :=
  of_decide_eq_true checkedBatch520.2.2.2.1

theorem checked524 : fastSearch 4 10 [1, 0, 6, 3, 4, 7, 2, 5] = out524 :=
  of_decide_eq_true checkedBatch520.2.2.2.2

def out526 : List Schedule := []

def out527 : List Schedule := [[[[3], [1, 7], [4], [2], [0, 6], [5]], [[3, 7], [1], [4], [2, 6], [0], [5]], [[7], [3], [1, 4, 6], [2], [0], [5]], [[7], [3, 6], [4], [1], [2], [0, 5]], [[7], [6], [3], [4], [1, 2, 5], [0]], [[7], [6], [3, 4, 5], [2], [1], [0]]]]

def out529 : List Schedule := []

private theorem checkedBatch525 :
    (decide (fastNext 4 [1, 0, 3, 6, 4, 2, 7, 5] = [[[1], [0, 3, 6], [4], [2], [7], [5]],
      [[1], [0, 3], [6], [4], [2, 7], [5]],
      [[1], [0], [3, 6], [4], [2, 7], [5]]]) = true) ∧
    (decide (fastSearch 4 10 [1, 3, 0, 7, 4, 2, 6, 5] = out526) = true) ∧
    (decide (fastSearch 4 10 [3, 1, 7, 4, 2, 0, 6, 5] = out527) = true) ∧
    (decide (fastNext 4 [1, 3, 0, 2, 4, 7, 6, 5] = [[[1, 3], [0, 2], [4], [7], [6], [5]],
      [[1], [3], [0], [2, 4, 7], [6], [5]],
      [[1, 3], [0, 2, 4, 7], [6], [5]]]) = true) ∧
    (decide (fastSearch 4 11 [1, 3, 0, 7, 6, 4, 2, 5] = out529) = true) := by decide +kernel

theorem next525 : fastNext 4 [1, 0, 3, 6, 4, 2, 7, 5] = [[[1], [0, 3, 6], [4], [2], [7], [5]], [[1], [0, 3], [6], [4], [2, 7], [5]], [[1], [0], [3, 6], [4], [2, 7], [5]]] :=
  of_decide_eq_true checkedBatch525.1

theorem checked526 : fastSearch 4 10 [1, 3, 0, 7, 4, 2, 6, 5] = out526 :=
  of_decide_eq_true checkedBatch525.2.1

theorem checked527 : fastSearch 4 10 [3, 1, 7, 4, 2, 0, 6, 5] = out527 :=
  of_decide_eq_true checkedBatch525.2.2.1

theorem next528 : fastNext 4 [1, 3, 0, 2, 4, 7, 6, 5] = [[[1, 3], [0, 2], [4], [7], [6], [5]], [[1], [3], [0], [2, 4, 7], [6], [5]], [[1, 3], [0, 2, 4, 7], [6], [5]]] :=
  of_decide_eq_true checkedBatch525.2.2.2.1

theorem checked529 : fastSearch 4 11 [1, 3, 0, 7, 6, 4, 2, 5] = out529 :=
  of_decide_eq_true checkedBatch525.2.2.2.2

def out531 : List Schedule := []

def out532 : List Schedule := []

def out533 : List Schedule := []

def out534 : List Schedule := []

private theorem checkedBatch530 :
    (decide (fastNext 4 [1, 0, 3, 2, 4, 6, 7, 5] = [[[1], [0], [3], [2, 4, 6], [7], [5]],
      [[1], [0, 3], [2], [4], [6, 7], [5]],
      [[1], [0, 3], [2, 4, 6, 7], [5]]]) = true) ∧
    (decide (fastSearch 4 12 [1, 4, 3, 2, 0, 6, 7, 5] = out531) = true) ∧
    (decide (fastSearch 4 11 [2, 1, 6, 0, 4, 3, 7, 5] = out532) = true) ∧
    (decide (fastSearch 4 11 [2, 1, 0, 6, 4, 7, 3, 5] = out533) = true) ∧
    (decide (fastSearch 4 10 [6, 2, 1, 0, 4, 7, 3, 5] = out534) = true) := by decide +kernel

theorem next530 : fastNext 4 [1, 0, 3, 2, 4, 6, 7, 5] = [[[1], [0], [3], [2, 4, 6], [7], [5]], [[1], [0, 3], [2], [4], [6, 7], [5]], [[1], [0, 3], [2, 4, 6, 7], [5]]] :=
  of_decide_eq_true checkedBatch530.1

theorem checked531 : fastSearch 4 12 [1, 4, 3, 2, 0, 6, 7, 5] = out531 :=
  of_decide_eq_true checkedBatch530.2.1

theorem checked532 : fastSearch 4 11 [2, 1, 6, 0, 4, 3, 7, 5] = out532 :=
  of_decide_eq_true checkedBatch530.2.2.1

theorem checked533 : fastSearch 4 11 [2, 1, 0, 6, 4, 7, 3, 5] = out533 :=
  of_decide_eq_true checkedBatch530.2.2.2.1

theorem checked534 : fastSearch 4 10 [6, 2, 1, 0, 4, 7, 3, 5] = out534 :=
  of_decide_eq_true checkedBatch530.2.2.2.2

def out535 : List Schedule := []

def out536 : List Schedule := []

def out537 : List Schedule := [[[[1], [2, 6], [7], [4], [0], [3, 5]], [[1], [6], [2, 7], [4], [0, 5], [3]], [[1, 6, 7], [2, 4], [5], [0], [3]], [[7], [6], [1], [4], [2, 5], [0, 3]], [[7], [6], [1, 4, 5], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

def out538 : List Schedule := []

def out539 : List Schedule := []

private theorem checkedBatch535 :
    (decide (fastSearch 4 10 [6, 2, 1, 4, 0, 7, 3, 5] = out535) = true) ∧
    (decide (fastSearch 4 10 [6, 2, 1, 0, 7, 4, 3, 5] = out536) = true) ∧
    (decide (fastSearch 4 10 [1, 2, 6, 7, 4, 0, 3, 5] = out537) = true) ∧
    (decide (fastSearch 4 10 [6, 2, 1, 7, 4, 0, 3, 5] = out538) = true) ∧
    (decide (fastSearch 4 10 [2, 1, 6, 0, 4, 7, 5, 3] = out539) = true) := by decide +kernel

theorem checked535 : fastSearch 4 10 [6, 2, 1, 4, 0, 7, 3, 5] = out535 :=
  of_decide_eq_true checkedBatch535.1

theorem checked536 : fastSearch 4 10 [6, 2, 1, 0, 7, 4, 3, 5] = out536 :=
  of_decide_eq_true checkedBatch535.2.1

theorem checked537 : fastSearch 4 10 [1, 2, 6, 7, 4, 0, 3, 5] = out537 :=
  of_decide_eq_true checkedBatch535.2.2.1

theorem checked538 : fastSearch 4 10 [6, 2, 1, 7, 4, 0, 3, 5] = out538 :=
  of_decide_eq_true checkedBatch535.2.2.2.1

theorem checked539 : fastSearch 4 10 [2, 1, 6, 0, 4, 7, 5, 3] = out539 :=
  of_decide_eq_true checkedBatch535.2.2.2.2

end MarkedDeterminantCoverage4
