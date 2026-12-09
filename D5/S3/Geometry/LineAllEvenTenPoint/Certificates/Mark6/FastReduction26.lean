/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction26
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction26.checked520
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out520 : List Schedule := []

def out521 : List Schedule := []

def out523 : List Schedule := []

def out524 : List Schedule := []

private theorem checkedBatch520 :
    (decide (fastSearch 6 10 [2, 3, 1, 5, 7, 4, 0, 6] = out520) = true) ∧
    (decide (fastSearch 6 10 [3, 2, 5, 1, 7, 4, 0, 6] = out521) = true) ∧
    (decide (fastNext 6 [2, 3, 1, 5, 0, 4, 7, 6] = [[[2, 3], [1, 5], [0], [4], [7], [6]],
      [[2, 3], [1], [5], [0, 4], [7], [6]],
      [[2], [3], [1, 5], [0, 4], [7], [6]],
      [[2, 3], [1], [5], [0], [4, 7], [6]],
      [[2], [3], [1, 5], [0], [4, 7], [6]],
      [[2], [3], [1], [5], [0, 4, 7], [6]],
      [[2, 3], [1, 5], [0, 4, 7], [6]]]) = true) ∧
    (decide (fastSearch 6 11 [2, 3, 1, 0, 5, 7, 4, 6] = out523) = true) ∧
    (decide (fastSearch 6 10 [2, 5, 3, 1, 0, 7, 4, 6] = out524) = true) := by decide +kernel

theorem checked520 : fastSearch 6 10 [2, 3, 1, 5, 7, 4, 0, 6] = out520 :=
  of_decide_eq_true checkedBatch520.1

theorem checked521 : fastSearch 6 10 [3, 2, 5, 1, 7, 4, 0, 6] = out521 :=
  of_decide_eq_true checkedBatch520.2.1

theorem next522 : fastNext 6 [2, 3, 1, 5, 0, 4, 7, 6] = [[[2, 3], [1, 5], [0], [4], [7], [6]], [[2, 3], [1], [5], [0, 4], [7], [6]], [[2], [3], [1, 5], [0, 4], [7], [6]], [[2, 3], [1], [5], [0], [4, 7], [6]], [[2], [3], [1, 5], [0], [4, 7], [6]], [[2], [3], [1], [5], [0, 4, 7], [6]], [[2, 3], [1, 5], [0, 4, 7], [6]]] :=
  of_decide_eq_true checkedBatch520.2.2.1

theorem checked523 : fastSearch 6 11 [2, 3, 1, 0, 5, 7, 4, 6] = out523 :=
  of_decide_eq_true checkedBatch520.2.2.2.1

theorem checked524 : fastSearch 6 10 [2, 5, 3, 1, 0, 7, 4, 6] = out524 :=
  of_decide_eq_true checkedBatch520.2.2.2.2

def out525 : List Schedule := []

def out526 : List Schedule := []

def out527 : List Schedule := []

private theorem checkedBatch525 :
    (decide (fastSearch 6 10 [2, 3, 1, 5, 7, 0, 4, 6] = out525) = true) ∧
    (decide (fastSearch 6 10 [2, 1, 5, 3, 7, 0, 4, 6] = out526) = true) ∧
    (decide (fastSearch 6 10 [2, 5, 3, 1, 0, 7, 6, 4] = out527) = true) ∧
    (decide (fastNext 6 [2, 1, 3, 5, 0, 7, 4, 6] = [[[2], [1, 3, 5], [0], [7], [4], [6]],
      [[2], [1, 3], [5], [0, 7], [4], [6]],
      [[2], [1], [3, 5], [0, 7], [4], [6]],
      [[2], [1, 3, 5], [0], [7], [4, 6]]]) = true) ∧
    (decide (fastNext 6 [2, 1, 3, 0, 5, 4, 7, 6] = [[[2], [1, 3], [0, 5], [4], [7], [6]],
      [[2], [1, 3], [0], [5], [4, 7], [6]],
      [[2], [1], [3], [0, 5], [4, 7], [6]]]) = true) := by decide +kernel

theorem checked525 : fastSearch 6 10 [2, 3, 1, 5, 7, 0, 4, 6] = out525 :=
  of_decide_eq_true checkedBatch525.1

theorem checked526 : fastSearch 6 10 [2, 1, 5, 3, 7, 0, 4, 6] = out526 :=
  of_decide_eq_true checkedBatch525.2.1

theorem checked527 : fastSearch 6 10 [2, 5, 3, 1, 0, 7, 6, 4] = out527 :=
  of_decide_eq_true checkedBatch525.2.2.1

theorem next528 : fastNext 6 [2, 1, 3, 5, 0, 7, 4, 6] = [[[2], [1, 3, 5], [0], [7], [4], [6]], [[2], [1, 3], [5], [0, 7], [4], [6]], [[2], [1], [3, 5], [0, 7], [4], [6]], [[2], [1, 3, 5], [0], [7], [4, 6]]] :=
  of_decide_eq_true checkedBatch525.2.2.2.1

theorem next529 : fastNext 6 [2, 1, 3, 0, 5, 4, 7, 6] = [[[2], [1, 3], [0, 5], [4], [7], [6]], [[2], [1, 3], [0], [5], [4, 7], [6]], [[2], [1], [3], [0, 5], [4, 7], [6]]] :=
  of_decide_eq_true checkedBatch525.2.2.2.2

def out530 : List Schedule := []

def out531 : List Schedule := []

def out532 : List Schedule := []

def out533 : List Schedule := []

private theorem checkedBatch530 :
    (decide (fastSearch 6 11 [2, 3, 1, 4, 0, 7, 5, 6] = out530) = true) ∧
    (decide (fastSearch 6 11 [2, 3, 1, 0, 7, 4, 5, 6] = out531) = true) ∧
    (decide (fastSearch 6 11 [2, 1, 3, 7, 4, 0, 5, 6] = out532) = true) ∧
    (decide (fastSearch 6 11 [2, 1, 3, 7, 4, 0, 6, 5] = out533) = true) ∧
    (decide (fastNext 6 [2, 1, 3, 0, 4, 7, 5, 6] = [[[2], [1, 3], [0, 4], [7], [5], [6]],
      [[2], [1, 3], [0], [4, 7], [5], [6]],
      [[2], [1], [3], [0, 4, 7], [5], [6]],
      [[2], [1], [3], [0, 4, 7], [5, 6]]]) = true) := by decide +kernel

theorem checked530 : fastSearch 6 11 [2, 3, 1, 4, 0, 7, 5, 6] = out530 :=
  of_decide_eq_true checkedBatch530.1

theorem checked531 : fastSearch 6 11 [2, 3, 1, 0, 7, 4, 5, 6] = out531 :=
  of_decide_eq_true checkedBatch530.2.1

theorem checked532 : fastSearch 6 11 [2, 1, 3, 7, 4, 0, 5, 6] = out532 :=
  of_decide_eq_true checkedBatch530.2.2.1

theorem checked533 : fastSearch 6 11 [2, 1, 3, 7, 4, 0, 6, 5] = out533 :=
  of_decide_eq_true checkedBatch530.2.2.2.1

theorem next534 : fastNext 6 [2, 1, 3, 0, 4, 7, 5, 6] = [[[2], [1, 3], [0, 4], [7], [5], [6]], [[2], [1, 3], [0], [4, 7], [5], [6]], [[2], [1], [3], [0, 4, 7], [5], [6]], [[2], [1], [3], [0, 4, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch530.2.2.2.2

def out535 : List Schedule := []

def out536 : List Schedule := []

def out537 : List Schedule := []

private theorem checkedBatch535 :
    (decide (fastSearch 6 10 [2, 4, 1, 7, 0, 3, 5, 6] = out535) = true) ∧
    (decide (fastSearch 6 10 [2, 1, 4, 7, 0, 5, 3, 6] = out536) = true) ∧
    (decide (fastSearch 6 10 [2, 4, 1, 7, 0, 6, 5, 3] = out537) = true) ∧
    (decide (fastNext 6 [2, 1, 4, 0, 7, 3, 5, 6] = [[[2], [1, 4], [0, 7], [3], [5], [6]],
      [[2], [1, 4], [0], [7], [3, 5], [6]],
      [[2], [1], [4], [0, 7], [3, 5], [6]],
      [[2], [1, 4], [0, 7], [3, 5, 6]]]) = true) ∧
    (decide (fastNext 6 [2, 1, 0, 4, 3, 7, 5, 6] = [[[2], [1], [0, 4], [3, 7], [5], [6]]]) = true) := by decide +kernel

theorem checked535 : fastSearch 6 10 [2, 4, 1, 7, 0, 3, 5, 6] = out535 :=
  of_decide_eq_true checkedBatch535.1

theorem checked536 : fastSearch 6 10 [2, 1, 4, 7, 0, 5, 3, 6] = out536 :=
  of_decide_eq_true checkedBatch535.2.1

theorem checked537 : fastSearch 6 10 [2, 4, 1, 7, 0, 6, 5, 3] = out537 :=
  of_decide_eq_true checkedBatch535.2.2.1

theorem next538 : fastNext 6 [2, 1, 4, 0, 7, 3, 5, 6] = [[[2], [1, 4], [0, 7], [3], [5], [6]], [[2], [1, 4], [0], [7], [3, 5], [6]], [[2], [1], [4], [0, 7], [3, 5], [6]], [[2], [1, 4], [0, 7], [3, 5, 6]]] :=
  of_decide_eq_true checkedBatch535.2.2.2.1

theorem next539 : fastNext 6 [2, 1, 0, 4, 3, 7, 5, 6] = [[[2], [1], [0, 4], [3, 7], [5], [6]]] :=
  of_decide_eq_true checkedBatch535.2.2.2.2

end MarkedDeterminantCoverage6
