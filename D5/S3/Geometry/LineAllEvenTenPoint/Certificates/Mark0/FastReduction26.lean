/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction26
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction26.next520
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out521 : List Schedule := []

def out522 : List Schedule := []

def out523 : List Schedule := []

def out524 : List Schedule := []

private theorem checkedBatch520 :
    (decide (fastNext 0 [0, 3, 1, 5, 2, 4, 6, 7] = [[[0], [3], [1, 5], [2, 4], [6], [7]],
      [[0], [3], [1, 5], [2], [4, 6], [7]],
      [[0], [3], [1], [5], [2, 4, 6], [7]],
      [[0, 3], [1], [5], [2, 4, 6], [7]],
      [[0], [3], [1, 5], [2], [4], [6, 7]],
      [[0], [3], [1], [5], [2, 4], [6, 7]],
      [[0, 3], [1, 5], [2, 4], [6, 7]],
      [[0], [3], [1], [5], [2], [4, 6, 7]],
      [[0, 3], [1], [5], [2], [4, 6, 7]],
      [[0, 3], [1], [5], [2, 4, 6, 7]],
      [[0, 3], [1, 5], [2, 4, 6, 7]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 5, 2, 1, 6, 4, 7] = out521) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 5, 2, 1, 6, 4, 7] = out522) = true) ∧
    (decide (fastSearch 0 11 [0, 3, 1, 6, 5, 2, 4, 7] = out523) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 1, 6, 5, 2, 4, 7] = out524) = true) := by decide +kernel

theorem next520 : fastNext 0 [0, 3, 1, 5, 2, 4, 6, 7] = [[[0], [3], [1, 5], [2, 4], [6], [7]], [[0], [3], [1, 5], [2], [4, 6], [7]], [[0], [3], [1], [5], [2, 4, 6], [7]], [[0, 3], [1], [5], [2, 4, 6], [7]], [[0], [3], [1, 5], [2], [4], [6, 7]], [[0], [3], [1], [5], [2, 4], [6, 7]], [[0, 3], [1, 5], [2, 4], [6, 7]], [[0], [3], [1], [5], [2], [4, 6, 7]], [[0, 3], [1], [5], [2], [4, 6, 7]], [[0, 3], [1], [5], [2, 4, 6, 7]], [[0, 3], [1, 5], [2, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch520.1

theorem checked521 : fastSearch 0 11 [0, 3, 5, 2, 1, 6, 4, 7] = out521 :=
  of_decide_eq_true checkedBatch520.2.1

theorem checked522 : fastSearch 0 11 [3, 0, 5, 2, 1, 6, 4, 7] = out522 :=
  of_decide_eq_true checkedBatch520.2.2.1

theorem checked523 : fastSearch 0 11 [0, 3, 1, 6, 5, 2, 4, 7] = out523 :=
  of_decide_eq_true checkedBatch520.2.2.2.1

theorem checked524 : fastSearch 0 11 [3, 0, 1, 6, 5, 2, 4, 7] = out524 :=
  of_decide_eq_true checkedBatch520.2.2.2.2

def out525 : List Schedule := []

def out526 : List Schedule := []

def out527 : List Schedule := []

def out528 : List Schedule := []

private theorem checkedBatch525 :
    (decide (fastSearch 0 11 [3, 0, 6, 5, 2, 1, 4, 7] = out525) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 5, 1, 2, 7, 6, 4] = out526) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 1, 5, 7, 6, 2, 4] = out527) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 1, 5, 7, 6, 2, 4] = out528) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 5, 2, 6, 7, 4] = [[[0], [3], [1, 5], [2, 6], [7], [4]],
      [[0], [3], [1, 5], [2], [6, 7], [4]],
      [[0], [3], [1], [5], [2, 6, 7], [4]],
      [[0, 3], [1], [5], [2, 6, 7], [4]]]) = true) := by decide +kernel

theorem checked525 : fastSearch 0 11 [3, 0, 6, 5, 2, 1, 4, 7] = out525 :=
  of_decide_eq_true checkedBatch525.1

theorem checked526 : fastSearch 0 10 [0, 3, 5, 1, 2, 7, 6, 4] = out526 :=
  of_decide_eq_true checkedBatch525.2.1

theorem checked527 : fastSearch 0 10 [0, 3, 1, 5, 7, 6, 2, 4] = out527 :=
  of_decide_eq_true checkedBatch525.2.2.1

theorem checked528 : fastSearch 0 10 [3, 0, 1, 5, 7, 6, 2, 4] = out528 :=
  of_decide_eq_true checkedBatch525.2.2.2.1

theorem next529 : fastNext 0 [0, 3, 1, 5, 2, 6, 7, 4] = [[[0], [3], [1, 5], [2, 6], [7], [4]], [[0], [3], [1, 5], [2], [6, 7], [4]], [[0], [3], [1], [5], [2, 6, 7], [4]], [[0, 3], [1], [5], [2, 6, 7], [4]]] :=
  of_decide_eq_true checkedBatch525.2.2.2.2

def out530 : List Schedule := []

def out531 : List Schedule := []

def out532 : List Schedule := []

def out534 : List Schedule := []

private theorem checkedBatch530 :
    (decide (fastSearch 0 11 [0, 3, 1, 2, 6, 5, 7, 4] = out530) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 2, 1, 6, 5, 7, 4] = out531) = true) ∧
    (decide (fastSearch 0 11 [3, 0, 6, 5, 2, 1, 7, 4] = out532) = true) ∧
    (decide (fastNext 0 [0, 3, 1, 2, 5, 6, 4, 7] = [[[0], [3], [1, 2, 5], [6], [4], [7]],
      [[0, 3], [1, 2, 5], [6], [4], [7]],
      [[0], [3], [1, 2], [5, 6], [4], [7]],
      [[0], [3], [1], [2, 5, 6], [4], [7]],
      [[0, 3], [1], [2, 5, 6], [4], [7]],
      [[0, 3], [1, 2, 5, 6], [4], [7]],
      [[0], [3], [1, 2], [5], [6], [4, 7]],
      [[0], [3], [1], [2, 5], [6], [4, 7]],
      [[0], [3], [1], [2], [5, 6], [4, 7]],
      [[0, 3], [1, 2], [5, 6], [4, 7]],
      [[0, 3], [1, 2, 5, 6], [4, 7]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 5, 3, 1, 2, 6, 4, 7] = out534) = true) := by decide +kernel

theorem checked530 : fastSearch 0 11 [0, 3, 1, 2, 6, 5, 7, 4] = out530 :=
  of_decide_eq_true checkedBatch530.1

theorem checked531 : fastSearch 0 11 [3, 0, 2, 1, 6, 5, 7, 4] = out531 :=
  of_decide_eq_true checkedBatch530.2.1

theorem checked532 : fastSearch 0 11 [3, 0, 6, 5, 2, 1, 7, 4] = out532 :=
  of_decide_eq_true checkedBatch530.2.2.1

theorem next533 : fastNext 0 [0, 3, 1, 2, 5, 6, 4, 7] = [[[0], [3], [1, 2, 5], [6], [4], [7]], [[0, 3], [1, 2, 5], [6], [4], [7]], [[0], [3], [1, 2], [5, 6], [4], [7]], [[0], [3], [1], [2, 5, 6], [4], [7]], [[0, 3], [1], [2, 5, 6], [4], [7]], [[0, 3], [1, 2, 5, 6], [4], [7]], [[0], [3], [1, 2], [5], [6], [4, 7]], [[0], [3], [1], [2, 5], [6], [4, 7]], [[0], [3], [1], [2], [5, 6], [4, 7]], [[0, 3], [1, 2], [5, 6], [4, 7]], [[0, 3], [1, 2, 5, 6], [4, 7]]] :=
  of_decide_eq_true checkedBatch530.2.2.2.1

theorem checked534 : fastSearch 0 11 [0, 5, 3, 1, 2, 6, 4, 7] = out534 :=
  of_decide_eq_true checkedBatch530.2.2.2.2

def out535 : List Schedule := []

def out536 : List Schedule := []

def out537 : List Schedule := []

def out538 : List Schedule := []

def out539 : List Schedule := []

private theorem checkedBatch535 :
    (decide (fastSearch 0 10 [0, 3, 6, 5, 1, 2, 4, 7] = out535) = true) ∧
    (decide (fastSearch 0 10 [3, 0, 6, 5, 1, 2, 4, 7] = out536) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 5, 1, 6, 4, 2, 7] = out537) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 1, 6, 5, 4, 2, 7] = out538) = true) ∧
    (decide (fastSearch 0 10 [0, 3, 1, 6, 5, 2, 7, 4] = out539) = true) := by decide +kernel

theorem checked535 : fastSearch 0 10 [0, 3, 6, 5, 1, 2, 4, 7] = out535 :=
  of_decide_eq_true checkedBatch535.1

theorem checked536 : fastSearch 0 10 [3, 0, 6, 5, 1, 2, 4, 7] = out536 :=
  of_decide_eq_true checkedBatch535.2.1

theorem checked537 : fastSearch 0 10 [0, 3, 5, 1, 6, 4, 2, 7] = out537 :=
  of_decide_eq_true checkedBatch535.2.2.1

theorem checked538 : fastSearch 0 10 [0, 3, 1, 6, 5, 4, 2, 7] = out538 :=
  of_decide_eq_true checkedBatch535.2.2.2.1

theorem checked539 : fastSearch 0 10 [0, 3, 1, 6, 5, 2, 7, 4] = out539 :=
  of_decide_eq_true checkedBatch535.2.2.2.2

end MarkedDeterminantCoverage0
