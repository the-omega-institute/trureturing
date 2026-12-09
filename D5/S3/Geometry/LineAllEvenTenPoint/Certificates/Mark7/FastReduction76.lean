/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction76
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction76.next1520
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1521 : List Schedule := []

def out1522 : List Schedule := []

def out1523 : List Schedule := []

def out1524 : List Schedule := []

private theorem checkedBatch1520 :
    (decide (fastNext 7 [3, 0, 6, 1, 4, 2, 5, 7] = [[[3], [0, 6], [1, 4], [2], [5], [7]],
      [[3], [0, 6], [1], [4], [2, 5], [7]],
      [[3], [0], [6], [1, 4], [2, 5], [7]],
      [[3], [0, 6], [1, 4], [2, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 6, 1, 2, 5, 4, 7] = out1521) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 1, 6, 5, 4, 2, 7] = out1522) = true) ∧
    (decide (fastSearch 7 10 [3, 6, 1, 0, 5, 4, 2, 7] = out1523) = true) ∧
    (decide (fastSearch 7 10 [3, 6, 1, 0, 2, 4, 7, 5] = out1524) = true) := by decide +kernel

theorem next1520 : fastNext 7 [3, 0, 6, 1, 4, 2, 5, 7] = [[[3], [0, 6], [1, 4], [2], [5], [7]], [[3], [0, 6], [1], [4], [2, 5], [7]], [[3], [0], [6], [1, 4], [2, 5], [7]], [[3], [0, 6], [1, 4], [2, 5, 7]]] :=
  of_decide_eq_true checkedBatch1520.1

theorem checked1521 : fastSearch 7 10 [3, 0, 6, 1, 2, 5, 4, 7] = out1521 :=
  of_decide_eq_true checkedBatch1520.2.1

theorem checked1522 : fastSearch 7 10 [3, 0, 1, 6, 5, 4, 2, 7] = out1522 :=
  of_decide_eq_true checkedBatch1520.2.2.1

theorem checked1523 : fastSearch 7 10 [3, 6, 1, 0, 5, 4, 2, 7] = out1523 :=
  of_decide_eq_true checkedBatch1520.2.2.2.1

theorem checked1524 : fastSearch 7 10 [3, 6, 1, 0, 2, 4, 7, 5] = out1524 :=
  of_decide_eq_true checkedBatch1520.2.2.2.2

def out1525 : List Schedule := []

def out1526 : List Schedule := []

def out1527 : List Schedule := []

def out1529 : List Schedule := []

private theorem checkedBatch1525 :
    (decide (fastSearch 7 10 [3, 6, 1, 0, 2, 7, 5, 4] = out1525) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 6, 1, 7, 5, 4, 2] = out1526) = true) ∧
    (decide (fastSearch 7 10 [3, 6, 1, 0, 7, 5, 4, 2] = out1527) = true) ∧
    (decide (fastNext 7 [3, 0, 1, 6, 2, 4, 5, 7] = [[[3], [0, 1, 6], [2], [4], [5], [7]],
      [[3], [0, 1], [6], [2, 4], [5], [7]],
      [[3], [0], [1, 6], [2, 4], [5], [7]],
      [[3], [0, 1], [6], [2], [4, 5], [7]],
      [[3], [0], [1, 6], [2], [4, 5], [7]],
      [[3], [0], [1], [6], [2, 4, 5], [7]],
      [[3], [0, 1, 6], [2, 4, 5], [7]],
      [[3], [0, 1, 6], [2], [4], [5, 7]],
      [[3], [0, 1, 6], [2], [4, 5, 7]],
      [[3], [0, 1], [6], [2, 4, 5, 7]],
      [[3], [0], [1, 6], [2, 4, 5, 7]],
      [[3], [0, 1, 6], [2, 4, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [6, 3, 0, 2, 1, 4, 5, 7] = out1529) = true) := by decide +kernel

theorem checked1525 : fastSearch 7 10 [3, 6, 1, 0, 2, 7, 5, 4] = out1525 :=
  of_decide_eq_true checkedBatch1525.1

theorem checked1526 : fastSearch 7 10 [3, 0, 6, 1, 7, 5, 4, 2] = out1526 :=
  of_decide_eq_true checkedBatch1525.2.1

theorem checked1527 : fastSearch 7 10 [3, 6, 1, 0, 7, 5, 4, 2] = out1527 :=
  of_decide_eq_true checkedBatch1525.2.2.1

theorem next1528 : fastNext 7 [3, 0, 1, 6, 2, 4, 5, 7] = [[[3], [0, 1, 6], [2], [4], [5], [7]], [[3], [0, 1], [6], [2, 4], [5], [7]], [[3], [0], [1, 6], [2, 4], [5], [7]], [[3], [0, 1], [6], [2], [4, 5], [7]], [[3], [0], [1, 6], [2], [4, 5], [7]], [[3], [0], [1], [6], [2, 4, 5], [7]], [[3], [0, 1, 6], [2, 4, 5], [7]], [[3], [0, 1, 6], [2], [4], [5, 7]], [[3], [0, 1, 6], [2], [4, 5, 7]], [[3], [0, 1], [6], [2, 4, 5, 7]], [[3], [0], [1, 6], [2, 4, 5, 7]], [[3], [0, 1, 6], [2, 4, 5, 7]]] :=
  of_decide_eq_true checkedBatch1525.2.2.2.1

theorem checked1529 : fastSearch 7 10 [6, 3, 0, 2, 1, 4, 5, 7] = out1529 :=
  of_decide_eq_true checkedBatch1525.2.2.2.2

def out1530 : List Schedule := []

def out1531 : List Schedule := []

def out1532 : List Schedule := []

def out1533 : List Schedule := []

def out1534 : List Schedule := []

private theorem checkedBatch1530 :
    (decide (fastSearch 7 10 [3, 0, 6, 2, 4, 1, 5, 7] = out1530) = true) ∧
    (decide (fastSearch 7 10 [0, 6, 3, 2, 4, 1, 5, 7] = out1531) = true) ∧
    (decide (fastSearch 7 10 [3, 0, 6, 2, 1, 5, 4, 7] = out1532) = true) ∧
    (decide (fastSearch 7 10 [0, 3, 6, 2, 5, 4, 1, 7] = out1533) = true) ∧
    (decide (fastSearch 7 10 [6, 3, 0, 2, 5, 4, 1, 7] = out1534) = true) := by decide +kernel

theorem checked1530 : fastSearch 7 10 [3, 0, 6, 2, 4, 1, 5, 7] = out1530 :=
  of_decide_eq_true checkedBatch1530.1

theorem checked1531 : fastSearch 7 10 [0, 6, 3, 2, 4, 1, 5, 7] = out1531 :=
  of_decide_eq_true checkedBatch1530.2.1

theorem checked1532 : fastSearch 7 10 [3, 0, 6, 2, 1, 5, 4, 7] = out1532 :=
  of_decide_eq_true checkedBatch1530.2.2.1

theorem checked1533 : fastSearch 7 10 [0, 3, 6, 2, 5, 4, 1, 7] = out1533 :=
  of_decide_eq_true checkedBatch1530.2.2.2.1

theorem checked1534 : fastSearch 7 10 [6, 3, 0, 2, 5, 4, 1, 7] = out1534 :=
  of_decide_eq_true checkedBatch1530.2.2.2.2

def out1535 : List Schedule := []

def out1536 : List Schedule := []

def out1537 : List Schedule := []

def out1538 : List Schedule := []

private theorem checkedBatch1535 :
    (decide (fastSearch 7 10 [6, 3, 0, 2, 1, 4, 7, 5] = out1535) = true) ∧
    (decide (fastSearch 7 10 [6, 3, 0, 2, 1, 7, 5, 4] = out1536) = true) ∧
    (decide (fastSearch 7 10 [0, 6, 3, 2, 7, 5, 4, 1] = out1537) = true) ∧
    (decide (fastSearch 7 10 [6, 3, 0, 2, 7, 5, 4, 1] = out1538) = true) ∧
    (decide (fastNext 7 [0, 3, 6, 2, 1, 4, 5, 7] = [[[0, 3, 6], [2], [1], [4], [5], [7]],
      [[0, 3], [6], [2], [1, 4], [5], [7]],
      [[0], [3, 6], [2], [1, 4], [5], [7]],
      [[0, 3], [6], [2], [1], [4, 5], [7]],
      [[0], [3, 6], [2], [1], [4, 5], [7]],
      [[0], [3], [6], [2], [1, 4, 5], [7]],
      [[0, 3, 6], [2], [1, 4, 5], [7]],
      [[0, 3, 6], [2], [1], [4], [5, 7]],
      [[0, 3, 6], [2], [1], [4, 5, 7]],
      [[0, 3], [6], [2], [1, 4, 5, 7]],
      [[0], [3, 6], [2], [1, 4, 5, 7]],
      [[0, 3, 6], [2], [1, 4, 5, 7]]]) = true) := by decide +kernel

theorem checked1535 : fastSearch 7 10 [6, 3, 0, 2, 1, 4, 7, 5] = out1535 :=
  of_decide_eq_true checkedBatch1535.1

theorem checked1536 : fastSearch 7 10 [6, 3, 0, 2, 1, 7, 5, 4] = out1536 :=
  of_decide_eq_true checkedBatch1535.2.1

theorem checked1537 : fastSearch 7 10 [0, 6, 3, 2, 7, 5, 4, 1] = out1537 :=
  of_decide_eq_true checkedBatch1535.2.2.1

theorem checked1538 : fastSearch 7 10 [6, 3, 0, 2, 7, 5, 4, 1] = out1538 :=
  of_decide_eq_true checkedBatch1535.2.2.2.1

theorem next1539 : fastNext 7 [0, 3, 6, 2, 1, 4, 5, 7] = [[[0, 3, 6], [2], [1], [4], [5], [7]], [[0, 3], [6], [2], [1, 4], [5], [7]], [[0], [3, 6], [2], [1, 4], [5], [7]], [[0, 3], [6], [2], [1], [4, 5], [7]], [[0], [3, 6], [2], [1], [4, 5], [7]], [[0], [3], [6], [2], [1, 4, 5], [7]], [[0, 3, 6], [2], [1, 4, 5], [7]], [[0, 3, 6], [2], [1], [4], [5, 7]], [[0, 3, 6], [2], [1], [4, 5, 7]], [[0, 3], [6], [2], [1, 4, 5, 7]], [[0], [3, 6], [2], [1, 4, 5, 7]], [[0, 3, 6], [2], [1, 4, 5, 7]]] :=
  of_decide_eq_true checkedBatch1535.2.2.2.2

end MarkedDeterminantCoverage7
