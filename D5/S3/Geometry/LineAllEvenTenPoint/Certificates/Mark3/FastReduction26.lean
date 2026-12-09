/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction26
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction26.checked520
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out520 : List Schedule := []

def out521 : List Schedule := []

def out522 : List Schedule := []

def out523 : List Schedule := []

private theorem checkedBatch520 :
    (decide (fastSearch 3 9 [2, 1, 6, 3, 0, 7, 5, 4] = out520) = true) ∧
    (decide (fastSearch 3 9 [1, 6, 2, 3, 0, 7, 5, 4] = out521) = true) ∧
    (decide (fastSearch 3 9 [1, 2, 6, 3, 7, 0, 5, 4] = out522) = true) ∧
    (decide (fastSearch 3 9 [6, 2, 1, 3, 7, 0, 5, 4] = out523) = true) ∧
    (decide (fastNext 3 [1, 2, 6, 3, 0, 7, 4, 5] = [[[1, 2, 6], [3], [0], [7], [4], [5]],
      [[1, 2], [6], [3], [0, 7], [4], [5]],
      [[1], [2, 6], [3], [0, 7], [4], [5]],
      [[1, 2], [6], [3], [0], [7], [4, 5]],
      [[1], [2, 6], [3], [0], [7], [4, 5]],
      [[1], [2], [6], [3], [0, 7], [4, 5]],
      [[1, 2, 6], [3], [0, 7], [4, 5]]]) = true) := by decide +kernel

theorem checked520 : fastSearch 3 9 [2, 1, 6, 3, 0, 7, 5, 4] = out520 :=
  of_decide_eq_true checkedBatch520.1

theorem checked521 : fastSearch 3 9 [1, 6, 2, 3, 0, 7, 5, 4] = out521 :=
  of_decide_eq_true checkedBatch520.2.1

theorem checked522 : fastSearch 3 9 [1, 2, 6, 3, 7, 0, 5, 4] = out522 :=
  of_decide_eq_true checkedBatch520.2.2.1

theorem checked523 : fastSearch 3 9 [6, 2, 1, 3, 7, 0, 5, 4] = out523 :=
  of_decide_eq_true checkedBatch520.2.2.2.1

theorem next524 : fastNext 3 [1, 2, 6, 3, 0, 7, 4, 5] = [[[1, 2, 6], [3], [0], [7], [4], [5]], [[1, 2], [6], [3], [0, 7], [4], [5]], [[1], [2, 6], [3], [0, 7], [4], [5]], [[1, 2], [6], [3], [0], [7], [4, 5]], [[1], [2, 6], [3], [0], [7], [4, 5]], [[1], [2], [6], [3], [0, 7], [4, 5]], [[1, 2, 6], [3], [0, 7], [4, 5]]] :=
  of_decide_eq_true checkedBatch520.2.2.2.2

def out525 : List Schedule := []

def out526 : List Schedule := []

def out527 : List Schedule := []

def out528 : List Schedule := []

def out529 : List Schedule := []

private theorem checkedBatch525 :
    (decide (fastSearch 3 10 [2, 1, 0, 3, 7, 6, 4, 5] = out525) = true) ∧
    (decide (fastSearch 3 10 [2, 1, 7, 6, 3, 0, 4, 5] = out526) = true) ∧
    (decide (fastSearch 3 10 [1, 2, 0, 3, 7, 6, 5, 4] = out527) = true) ∧
    (decide (fastSearch 3 10 [2, 1, 3, 0, 7, 6, 5, 4] = out528) = true) ∧
    (decide (fastSearch 3 10 [2, 1, 0, 7, 6, 3, 5, 4] = out529) = true) := by decide +kernel

theorem checked525 : fastSearch 3 10 [2, 1, 0, 3, 7, 6, 4, 5] = out525 :=
  of_decide_eq_true checkedBatch525.1

theorem checked526 : fastSearch 3 10 [2, 1, 7, 6, 3, 0, 4, 5] = out526 :=
  of_decide_eq_true checkedBatch525.2.1

theorem checked527 : fastSearch 3 10 [1, 2, 0, 3, 7, 6, 5, 4] = out527 :=
  of_decide_eq_true checkedBatch525.2.2.1

theorem checked528 : fastSearch 3 10 [2, 1, 3, 0, 7, 6, 5, 4] = out528 :=
  of_decide_eq_true checkedBatch525.2.2.2.1

theorem checked529 : fastSearch 3 10 [2, 1, 0, 7, 6, 3, 5, 4] = out529 :=
  of_decide_eq_true checkedBatch525.2.2.2.2

def out530 : List Schedule := [[[[1, 2, 7], [6], [3], [0], [5], [4]], [[7], [2], [1, 6], [3], [0, 5], [4]], [[7], [2], [6], [1, 3, 5], [0], [4]], [[7], [2, 6], [5], [3], [1], [0, 4]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[1, 2, 7], [6], [3], [0], [5], [4]], [[7], [2], [1, 6], [3], [0, 5], [4]], [[7], [2, 6], [1], [3], [5], [0, 4]], [[7], [6], [2], [1, 3, 5], [4], [0]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[1, 2, 7], [6], [3], [0], [5], [4]], [[7], [2], [1, 6], [3], [0, 5], [4]], [[7], [2, 6], [1, 3, 5], [0, 4]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[1], [2, 7], [6], [3], [0, 5], [4]], [[1, 7], [2], [6], [3], [5], [0, 4]], [[7], [1, 2, 6], [3], [5], [4], [0]], [[7], [6], [2], [1, 3, 5], [4], [0]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

def out531 : List Schedule := [[[[2], [1, 7], [6], [3], [0, 5], [4]], [[2, 7], [1, 6], [3], [5], [0], [4]], [[7], [2], [6], [1, 3, 5], [0], [4]], [[7], [2, 6], [5], [3], [1], [0, 4]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [1, 7], [6], [3], [0, 5], [4]], [[2, 7], [1, 6], [3], [5], [0], [4]], [[7], [2, 6], [1], [3], [5], [0, 4]], [[7], [6], [2], [1, 3, 5], [4], [0]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [1, 7], [6], [3], [0, 5], [4]], [[2, 7], [1, 6], [3], [5], [0], [4]], [[7], [2, 6], [1, 3, 5], [0, 4]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

def out533 : List Schedule := []

private theorem checkedBatch530 :
    (decide (fastSearch 3 10 [1, 2, 7, 6, 3, 0, 5, 4] = out530) = true) ∧
    (decide (fastSearch 3 10 [2, 1, 7, 6, 3, 0, 5, 4] = out531) = true) ∧
    (decide (fastNext 3 [1, 2, 0, 3, 6, 7, 4, 5] = [[[1], [2], [0, 3, 6], [7], [4], [5]],
      [[1, 2], [0], [3], [6, 7], [4], [5]],
      [[1, 2], [0, 3, 6, 7], [4], [5]],
      [[1, 2], [0], [3], [6], [7], [4, 5]],
      [[1, 2], [0, 3, 6], [7], [4, 5]],
      [[1], [2], [0], [3], [6, 7], [4, 5]],
      [[1, 2], [0, 3], [6, 7], [4, 5]],
      [[1, 2], [0], [3, 6, 7], [4, 5]],
      [[1], [2], [0, 3, 6, 7], [4, 5]],
      [[1, 2], [0, 3, 6, 7], [4, 5]]]) = true) ∧
    (decide (fastSearch 3 11 [1, 6, 3, 2, 0, 7, 4, 5] = out533) = true) ∧
    (decide (fastNext 3 [1, 0, 2, 3, 6, 4, 7, 5] = [[[1], [0], [2, 3, 6], [4], [7], [5]],
      [[1], [0, 2], [3], [6], [4, 7], [5]],
      [[1], [0, 2, 3, 6], [4, 7], [5]]]) = true) := by decide +kernel

theorem checked530 : fastSearch 3 10 [1, 2, 7, 6, 3, 0, 5, 4] = out530 :=
  of_decide_eq_true checkedBatch530.1

theorem checked531 : fastSearch 3 10 [2, 1, 7, 6, 3, 0, 5, 4] = out531 :=
  of_decide_eq_true checkedBatch530.2.1

theorem next532 : fastNext 3 [1, 2, 0, 3, 6, 7, 4, 5] = [[[1], [2], [0, 3, 6], [7], [4], [5]], [[1, 2], [0], [3], [6, 7], [4], [5]], [[1, 2], [0, 3, 6, 7], [4], [5]], [[1, 2], [0], [3], [6], [7], [4, 5]], [[1, 2], [0, 3, 6], [7], [4, 5]], [[1], [2], [0], [3], [6, 7], [4, 5]], [[1, 2], [0, 3], [6, 7], [4, 5]], [[1, 2], [0], [3, 6, 7], [4, 5]], [[1], [2], [0, 3, 6, 7], [4, 5]], [[1, 2], [0, 3, 6, 7], [4, 5]]] :=
  of_decide_eq_true checkedBatch530.2.2.1

theorem checked533 : fastSearch 3 11 [1, 6, 3, 2, 0, 7, 4, 5] = out533 :=
  of_decide_eq_true checkedBatch530.2.2.2.1

theorem next534 : fastNext 3 [1, 0, 2, 3, 6, 4, 7, 5] = [[[1], [0], [2, 3, 6], [4], [7], [5]], [[1], [0, 2], [3], [6], [4, 7], [5]], [[1], [0, 2, 3, 6], [4, 7], [5]]] :=
  of_decide_eq_true checkedBatch530.2.2.2.2

def out535 : List Schedule := []

def out536 : List Schedule := []

def out537 : List Schedule := []

def out538 : List Schedule := []

private theorem checkedBatch535 :
    (decide (fastSearch 3 10 [1, 3, 6, 2, 7, 0, 4, 5] = out535) = true) ∧
    (decide (fastSearch 3 10 [1, 3, 6, 2, 0, 7, 5, 4] = out536) = true) ∧
    (decide (fastSearch 3 10 [1, 3, 2, 6, 7, 0, 5, 4] = out537) = true) ∧
    (decide (fastSearch 3 10 [3, 1, 6, 2, 7, 0, 5, 4] = out538) = true) ∧
    (decide (fastNext 3 [1, 3, 2, 6, 0, 7, 4, 5] = [[[1], [3], [2, 6], [0, 7], [4], [5]],
      [[1], [3], [2, 6], [0], [7], [4, 5]],
      [[1], [3], [2], [6], [0, 7], [4, 5]],
      [[1, 3], [2, 6], [0, 7], [4, 5]]]) = true) := by decide +kernel

theorem checked535 : fastSearch 3 10 [1, 3, 6, 2, 7, 0, 4, 5] = out535 :=
  of_decide_eq_true checkedBatch535.1

theorem checked536 : fastSearch 3 10 [1, 3, 6, 2, 0, 7, 5, 4] = out536 :=
  of_decide_eq_true checkedBatch535.2.1

theorem checked537 : fastSearch 3 10 [1, 3, 2, 6, 7, 0, 5, 4] = out537 :=
  of_decide_eq_true checkedBatch535.2.2.1

theorem checked538 : fastSearch 3 10 [3, 1, 6, 2, 7, 0, 5, 4] = out538 :=
  of_decide_eq_true checkedBatch535.2.2.2.1

theorem next539 : fastNext 3 [1, 3, 2, 6, 0, 7, 4, 5] = [[[1], [3], [2, 6], [0, 7], [4], [5]], [[1], [3], [2, 6], [0], [7], [4, 5]], [[1], [3], [2], [6], [0, 7], [4, 5]], [[1, 3], [2, 6], [0, 7], [4, 5]]] :=
  of_decide_eq_true checkedBatch535.2.2.2.2

end MarkedDeterminantCoverage3
