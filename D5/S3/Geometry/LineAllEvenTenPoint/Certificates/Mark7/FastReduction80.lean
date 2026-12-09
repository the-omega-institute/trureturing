/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction80
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction80.checked1600
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out1600 : List Schedule := []

def out1601 : List Schedule := []

def out1602 : List Schedule := []

def out1603 : List Schedule := []

def out1604 : List Schedule := []

private theorem checkedBatch1600 :
    (decide (fastSearch 7 10 [0, 6, 2, 4, 1, 5, 3, 7] = out1600) = true) ∧
    (decide (fastSearch 7 10 [0, 2, 6, 4, 5, 3, 1, 7] = out1601) = true) ∧
    (decide (fastSearch 7 10 [6, 2, 0, 4, 5, 3, 1, 7] = out1602) = true) ∧
    (decide (fastSearch 7 10 [6, 2, 0, 4, 1, 3, 7, 5] = out1603) = true) ∧
    (decide (fastSearch 7 10 [6, 2, 0, 4, 1, 7, 5, 3] = out1604) = true) := by decide +kernel

theorem checked1600 : fastSearch 7 10 [0, 6, 2, 4, 1, 5, 3, 7] = out1600 :=
  of_decide_eq_true checkedBatch1600.1

theorem checked1601 : fastSearch 7 10 [0, 2, 6, 4, 5, 3, 1, 7] = out1601 :=
  of_decide_eq_true checkedBatch1600.2.1

theorem checked1602 : fastSearch 7 10 [6, 2, 0, 4, 5, 3, 1, 7] = out1602 :=
  of_decide_eq_true checkedBatch1600.2.2.1

theorem checked1603 : fastSearch 7 10 [6, 2, 0, 4, 1, 3, 7, 5] = out1603 :=
  of_decide_eq_true checkedBatch1600.2.2.2.1

theorem checked1604 : fastSearch 7 10 [6, 2, 0, 4, 1, 7, 5, 3] = out1604 :=
  of_decide_eq_true checkedBatch1600.2.2.2.2

def out1605 : List Schedule := []

def out1606 : List Schedule := []

def out1607 : List Schedule := []

def out1609 : List Schedule := []

private theorem checkedBatch1605 :
    (decide (fastSearch 7 10 [2, 0, 6, 4, 7, 5, 3, 1] = out1605) = true) ∧
    (decide (fastSearch 7 10 [0, 6, 2, 4, 7, 5, 3, 1] = out1606) = true) ∧
    (decide (fastSearch 7 10 [6, 2, 0, 4, 7, 5, 3, 1] = out1607) = true) ∧
    (decide (fastNext 7 [0, 2, 6, 4, 1, 3, 5, 7] = [[[0, 2, 6], [4], [1], [3], [5], [7]],
      [[0, 2], [6], [4], [1, 3], [5], [7]],
      [[0], [2, 6], [4], [1, 3], [5], [7]],
      [[0, 2], [6], [4], [1], [3, 5], [7]],
      [[0], [2, 6], [4], [1], [3, 5], [7]],
      [[0], [2], [6], [4], [1, 3, 5], [7]],
      [[0, 2, 6], [4], [1, 3, 5], [7]],
      [[0, 2, 6], [4], [1], [3], [5, 7]],
      [[0, 2, 6], [4], [1], [3, 5, 7]],
      [[0, 2], [6], [4], [1, 3, 5, 7]],
      [[0], [2, 6], [4], [1, 3, 5, 7]],
      [[0, 2, 6], [4], [1, 3, 5, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 1, 4, 6, 5, 3, 7] = out1609) = true) := by decide +kernel

theorem checked1605 : fastSearch 7 10 [2, 0, 6, 4, 7, 5, 3, 1] = out1605 :=
  of_decide_eq_true checkedBatch1605.1

theorem checked1606 : fastSearch 7 10 [0, 6, 2, 4, 7, 5, 3, 1] = out1606 :=
  of_decide_eq_true checkedBatch1605.2.1

theorem checked1607 : fastSearch 7 10 [6, 2, 0, 4, 7, 5, 3, 1] = out1607 :=
  of_decide_eq_true checkedBatch1605.2.2.1

theorem next1608 : fastNext 7 [0, 2, 6, 4, 1, 3, 5, 7] = [[[0, 2, 6], [4], [1], [3], [5], [7]], [[0, 2], [6], [4], [1, 3], [5], [7]], [[0], [2, 6], [4], [1, 3], [5], [7]], [[0, 2], [6], [4], [1], [3, 5], [7]], [[0], [2, 6], [4], [1], [3, 5], [7]], [[0], [2], [6], [4], [1, 3, 5], [7]], [[0, 2, 6], [4], [1, 3, 5], [7]], [[0, 2, 6], [4], [1], [3], [5, 7]], [[0, 2, 6], [4], [1], [3, 5, 7]], [[0, 2], [6], [4], [1, 3, 5, 7]], [[0], [2, 6], [4], [1, 3, 5, 7]], [[0, 2, 6], [4], [1, 3, 5, 7]]] :=
  of_decide_eq_true checkedBatch1605.2.2.2.1

theorem checked1609 : fastSearch 7 11 [2, 0, 1, 4, 6, 5, 3, 7] = out1609 :=
  of_decide_eq_true checkedBatch1605.2.2.2.2

def out1610 : List Schedule := []

def out1611 : List Schedule := []

def out1613 : List Schedule := []

def out1614 : List Schedule := []

private theorem checkedBatch1610 :
    (decide (fastSearch 7 10 [4, 2, 0, 1, 6, 5, 3, 7] = out1610) = true) ∧
    (decide (fastSearch 7 10 [4, 2, 0, 1, 6, 5, 7, 3] = out1611) = true) ∧
    (decide (fastNext 7 [0, 2, 4, 1, 6, 5, 3, 7] = [[[0, 2, 4], [1], [6], [5], [3], [7]],
      [[0, 2], [4], [1, 6], [5], [3], [7]],
      [[0], [2, 4], [1, 6], [5], [3], [7]],
      [[0, 2, 4], [1], [6], [5], [3, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [0, 2, 1, 6, 4, 5, 3, 7] = out1613) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 6, 4, 1, 5, 3, 7] = out1614) = true) := by decide +kernel

theorem checked1610 : fastSearch 7 10 [4, 2, 0, 1, 6, 5, 3, 7] = out1610 :=
  of_decide_eq_true checkedBatch1610.1

theorem checked1611 : fastSearch 7 10 [4, 2, 0, 1, 6, 5, 7, 3] = out1611 :=
  of_decide_eq_true checkedBatch1610.2.1

theorem next1612 : fastNext 7 [0, 2, 4, 1, 6, 5, 3, 7] = [[[0, 2, 4], [1], [6], [5], [3], [7]], [[0, 2], [4], [1, 6], [5], [3], [7]], [[0], [2, 4], [1, 6], [5], [3], [7]], [[0, 2, 4], [1], [6], [5], [3, 7]]] :=
  of_decide_eq_true checkedBatch1610.2.2.1

theorem checked1613 : fastSearch 7 11 [0, 2, 1, 6, 4, 5, 3, 7] = out1613 :=
  of_decide_eq_true checkedBatch1610.2.2.2.1

theorem checked1614 : fastSearch 7 11 [2, 0, 6, 4, 1, 5, 3, 7] = out1614 :=
  of_decide_eq_true checkedBatch1610.2.2.2.2

def out1615 : List Schedule := []

def out1616 : List Schedule := []

def out1617 : List Schedule := []

def out1618 : List Schedule := []

def out1619 : List Schedule := []

private theorem checkedBatch1615 :
    (decide (fastSearch 7 11 [0, 2, 6, 4, 1, 3, 7, 5] = out1615) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 4, 1, 6, 7, 5, 3] = out1616) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 1, 6, 4, 7, 5, 3] = out1617) = true) ∧
    (decide (fastSearch 7 11 [0, 2, 6, 4, 1, 7, 5, 3] = out1618) = true) ∧
    (decide (fastSearch 7 11 [2, 0, 6, 4, 1, 7, 5, 3] = out1619) = true) := by decide +kernel

theorem checked1615 : fastSearch 7 11 [0, 2, 6, 4, 1, 3, 7, 5] = out1615 :=
  of_decide_eq_true checkedBatch1615.1

theorem checked1616 : fastSearch 7 11 [2, 0, 4, 1, 6, 7, 5, 3] = out1616 :=
  of_decide_eq_true checkedBatch1615.2.1

theorem checked1617 : fastSearch 7 11 [2, 0, 1, 6, 4, 7, 5, 3] = out1617 :=
  of_decide_eq_true checkedBatch1615.2.2.1

theorem checked1618 : fastSearch 7 11 [0, 2, 6, 4, 1, 7, 5, 3] = out1618 :=
  of_decide_eq_true checkedBatch1615.2.2.2.1

theorem checked1619 : fastSearch 7 11 [2, 0, 6, 4, 1, 7, 5, 3] = out1619 :=
  of_decide_eq_true checkedBatch1615.2.2.2.2

end MarkedDeterminantCoverage7
