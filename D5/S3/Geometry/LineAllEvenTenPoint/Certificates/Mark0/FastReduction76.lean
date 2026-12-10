/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction76
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction76.checked1520
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1520 : List Schedule := []

def out1522 : List Schedule := []

def out1523 : List Schedule := []

def out1524 : List Schedule := []

private theorem checkedBatch1520 :
    (decide (fastSearch 0 10 [4, 0, 3, 1, 7, 2, 6, 5] = out1520) = true) ∧
    (decide (fastNext 0 [0, 4, 1, 3, 2, 7, 5, 6] = [[[0], [4], [1, 3], [2, 7], [5], [6]],
      [[0], [4], [1, 3], [2], [7], [5, 6]],
      [[0], [4], [1], [3], [2, 7], [5, 6]],
      [[0, 4], [1, 3], [2, 7], [5, 6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 7, 2, 1, 3, 5, 6] = out1522) = true) ∧
    (decide (fastSearch 0 10 [4, 0, 7, 2, 1, 3, 5, 6] = out1523) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 7, 1, 5, 2, 3, 6] = out1524) = true) := by decide +kernel

theorem checked1520 : fastSearch 0 10 [4, 0, 3, 1, 7, 2, 6, 5] = out1520 :=
  of_decide_eq_true checkedBatch1520.1

theorem next1521 : fastNext 0 [0, 4, 1, 3, 2, 7, 5, 6] = [[[0], [4], [1, 3], [2, 7], [5], [6]], [[0], [4], [1, 3], [2], [7], [5, 6]], [[0], [4], [1], [3], [2, 7], [5, 6]], [[0, 4], [1, 3], [2, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch1520.2.1

theorem checked1522 : fastSearch 0 10 [0, 4, 7, 2, 1, 3, 5, 6] = out1522 :=
  of_decide_eq_true checkedBatch1520.2.2.1

theorem checked1523 : fastSearch 0 10 [4, 0, 7, 2, 1, 3, 5, 6] = out1523 :=
  of_decide_eq_true checkedBatch1520.2.2.2.1

theorem checked1524 : fastSearch 0 9 [0, 4, 7, 1, 5, 2, 3, 6] = out1524 :=
  of_decide_eq_true checkedBatch1520.2.2.2.2

def out1525 : List Schedule := []

def out1526 : List Schedule := []

def out1528 : List Schedule := []

def out1529 : List Schedule := []

private theorem checkedBatch1525 :
    (decide (fastSearch 0 9 [0, 4, 7, 1, 2, 5, 6, 3] = out1525) = true) ∧
    (decide (fastSearch 0 9 [4, 0, 7, 1, 5, 2, 6, 3] = out1526) = true) ∧
    (decide (fastNext 0 [0, 4, 1, 7, 2, 5, 3, 6] = [[[0], [4], [1, 7], [2, 5], [3], [6]],
      [[0], [4], [1, 7], [2], [5], [3, 6]],
      [[0], [4], [1], [7], [2, 5], [3, 6]],
      [[0, 4], [1, 7], [2, 5], [3, 6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 1, 7, 2, 3, 6, 5] = out1528) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 1, 2, 7, 6, 5, 3] = out1529) = true) := by decide +kernel

theorem checked1525 : fastSearch 0 9 [0, 4, 7, 1, 2, 5, 6, 3] = out1525 :=
  of_decide_eq_true checkedBatch1525.1

theorem checked1526 : fastSearch 0 9 [4, 0, 7, 1, 5, 2, 6, 3] = out1526 :=
  of_decide_eq_true checkedBatch1525.2.1

theorem next1527 : fastNext 0 [0, 4, 1, 7, 2, 5, 3, 6] = [[[0], [4], [1, 7], [2, 5], [3], [6]], [[0], [4], [1, 7], [2], [5], [3, 6]], [[0], [4], [1], [7], [2, 5], [3, 6]], [[0, 4], [1, 7], [2, 5], [3, 6]]] :=
  of_decide_eq_true checkedBatch1525.2.2.1

theorem checked1528 : fastSearch 0 10 [0, 4, 1, 7, 2, 3, 6, 5] = out1528 :=
  of_decide_eq_true checkedBatch1525.2.2.2.1

theorem checked1529 : fastSearch 0 10 [0, 4, 1, 2, 7, 6, 5, 3] = out1529 :=
  of_decide_eq_true checkedBatch1525.2.2.2.2

def out1530 : List Schedule := []

def out1531 : List Schedule := []

def out1532 : List Schedule := []

def out1534 : List Schedule := []

private theorem checkedBatch1530 :
    (decide (fastSearch 0 10 [4, 0, 1, 2, 7, 6, 5, 3] = out1530) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 7, 2, 1, 6, 5, 3] = out1531) = true) ∧
    (decide (fastSearch 0 10 [4, 0, 7, 2, 1, 6, 5, 3] = out1532) = true) ∧
    (decide (fastNext 0 [0, 4, 1, 2, 7, 3, 5, 6] = [[[0], [4], [1, 2, 7], [3], [5], [6]],
      [[0, 4], [1, 2, 7], [3], [5], [6]],
      [[0], [4], [1, 2], [7], [3, 5], [6]],
      [[0], [4], [1], [2, 7], [3, 5], [6]],
      [[0], [4], [1, 2], [7], [3], [5, 6]],
      [[0], [4], [1], [2, 7], [3], [5, 6]],
      [[0], [4], [1], [2], [7], [3, 5, 6]],
      [[0, 4], [1], [2], [7], [3, 5, 6]],
      [[0], [4], [1, 2, 7], [3, 5, 6]],
      [[0, 4], [1, 2, 7], [3, 5, 6]]]) = true) ∧
    (decide (fastSearch 0 10 [0, 7, 4, 1, 3, 2, 5, 6] = out1534) = true) := by decide +kernel

theorem checked1530 : fastSearch 0 10 [4, 0, 1, 2, 7, 6, 5, 3] = out1530 :=
  of_decide_eq_true checkedBatch1530.1

theorem checked1531 : fastSearch 0 10 [0, 4, 7, 2, 1, 6, 5, 3] = out1531 :=
  of_decide_eq_true checkedBatch1530.2.1

theorem checked1532 : fastSearch 0 10 [4, 0, 7, 2, 1, 6, 5, 3] = out1532 :=
  of_decide_eq_true checkedBatch1530.2.2.1

theorem next1533 : fastNext 0 [0, 4, 1, 2, 7, 3, 5, 6] = [[[0], [4], [1, 2, 7], [3], [5], [6]], [[0, 4], [1, 2, 7], [3], [5], [6]], [[0], [4], [1, 2], [7], [3, 5], [6]], [[0], [4], [1], [2, 7], [3, 5], [6]], [[0], [4], [1, 2], [7], [3], [5, 6]], [[0], [4], [1], [2, 7], [3], [5, 6]], [[0], [4], [1], [2], [7], [3, 5, 6]], [[0, 4], [1], [2], [7], [3, 5, 6]], [[0], [4], [1, 2, 7], [3, 5, 6]], [[0, 4], [1, 2, 7], [3, 5, 6]]] :=
  of_decide_eq_true checkedBatch1530.2.2.2.1

theorem checked1534 : fastSearch 0 10 [0, 7, 4, 1, 3, 2, 5, 6] = out1534 :=
  of_decide_eq_true checkedBatch1530.2.2.2.2

def out1535 : List Schedule := []

def out1536 : List Schedule := []

def out1537 : List Schedule := []

def out1538 : List Schedule := []

def out1539 : List Schedule := []

private theorem checkedBatch1535 :
    (decide (fastSearch 0 10 [0, 4, 1, 7, 3, 5, 2, 6] = out1535) = true) ∧
    (decide (fastSearch 0 10 [0, 1, 7, 4, 3, 5, 2, 6] = out1536) = true) ∧
    (decide (fastSearch 0 10 [7, 4, 1, 0, 3, 5, 2, 6] = out1537) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 1, 7, 3, 2, 6, 5] = out1538) = true) ∧
    (decide (fastSearch 0 10 [7, 4, 1, 0, 3, 2, 6, 5] = out1539) = true) := by decide +kernel

theorem checked1535 : fastSearch 0 10 [0, 4, 1, 7, 3, 5, 2, 6] = out1535 :=
  of_decide_eq_true checkedBatch1535.1

theorem checked1536 : fastSearch 0 10 [0, 1, 7, 4, 3, 5, 2, 6] = out1536 :=
  of_decide_eq_true checkedBatch1535.2.1

theorem checked1537 : fastSearch 0 10 [7, 4, 1, 0, 3, 5, 2, 6] = out1537 :=
  of_decide_eq_true checkedBatch1535.2.2.1

theorem checked1538 : fastSearch 0 10 [0, 4, 1, 7, 3, 2, 6, 5] = out1538 :=
  of_decide_eq_true checkedBatch1535.2.2.2.1

theorem checked1539 : fastSearch 0 10 [7, 4, 1, 0, 3, 2, 6, 5] = out1539 :=
  of_decide_eq_true checkedBatch1535.2.2.2.2

end MarkedDeterminantCoverage0
