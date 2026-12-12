/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction39
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction39.checked780
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out780 : List Schedule := []

def out781 : List Schedule := []

def out783 : List Schedule := []

def out784 : List Schedule := []

private theorem checkedBatch780 :
    (decide (fastSearch 0 10 [0, 2, 6, 3, 4, 7, 1, 5] = out780) = true) ∧
    (decide (fastSearch 0 10 [6, 3, 2, 0, 4, 7, 1, 5] = out781) = true) ∧
    (decide (fastNext 0 [0, 2, 3, 6, 4, 1, 7, 5] = [[[0], [2, 3, 6], [4], [1], [7], [5]],
      [[0], [2, 3], [6], [4], [1, 7], [5]],
      [[0], [2], [3, 6], [4], [1, 7], [5]],
      [[0, 2, 3, 6], [4], [1, 7], [5]]]) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 3, 6, 4, 1, 7, 5] = out783) = true) ∧
    (decide (fastSearch 0 11 [3, 2, 0, 6, 4, 1, 7, 5] = out784) = true) := by decide +kernel

theorem checked780 : fastSearch 0 10 [0, 2, 6, 3, 4, 7, 1, 5] = out780 :=
  of_decide_eq_true checkedBatch780.1

theorem checked781 : fastSearch 0 10 [6, 3, 2, 0, 4, 7, 1, 5] = out781 :=
  of_decide_eq_true checkedBatch780.2.1

theorem next782 : fastNext 0 [0, 2, 3, 6, 4, 1, 7, 5] = [[[0], [2, 3, 6], [4], [1], [7], [5]], [[0], [2, 3], [6], [4], [1, 7], [5]], [[0], [2], [3, 6], [4], [1, 7], [5]], [[0, 2, 3, 6], [4], [1, 7], [5]]] :=
  of_decide_eq_true checkedBatch780.2.2.1

theorem checked783 : fastSearch 0 11 [2, 0, 3, 6, 4, 1, 7, 5] = out783 :=
  of_decide_eq_true checkedBatch780.2.2.2.1

theorem checked784 : fastSearch 0 11 [3, 2, 0, 6, 4, 1, 7, 5] = out784 :=
  of_decide_eq_true checkedBatch780.2.2.2.2

def out785 : List Schedule := []

def out786 : List Schedule := []

def out787 : List Schedule := []

def out788 : List Schedule := []

def out789 : List Schedule := []

private theorem checkedBatch785 :
    (decide (fastSearch 0 11 [0, 3, 2, 1, 4, 7, 6, 5] = out785) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 3, 4, 1, 7, 6, 5] = out786) = true) ∧
    (decide (fastSearch 0 11 [3, 2, 0, 4, 1, 7, 6, 5] = out787) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 3, 1, 7, 6, 4, 5] = out788) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 3, 1, 7, 6, 4, 5] = out789) = true) := by decide +kernel

theorem checked785 : fastSearch 0 11 [0, 3, 2, 1, 4, 7, 6, 5] = out785 :=
  of_decide_eq_true checkedBatch785.1

theorem checked786 : fastSearch 0 11 [0, 2, 3, 4, 1, 7, 6, 5] = out786 :=
  of_decide_eq_true checkedBatch785.2.1

theorem checked787 : fastSearch 0 11 [3, 2, 0, 4, 1, 7, 6, 5] = out787 :=
  of_decide_eq_true checkedBatch785.2.2.1

theorem checked788 : fastSearch 0 11 [0, 2, 3, 1, 7, 6, 4, 5] = out788 :=
  of_decide_eq_true checkedBatch785.2.2.2.1

theorem checked789 : fastSearch 0 11 [2, 0, 3, 1, 7, 6, 4, 5] = out789 :=
  of_decide_eq_true checkedBatch785.2.2.2.2

def out790 : List Schedule := []

def out791 : List Schedule := []

def out792 : List Schedule := []

def out794 : List Schedule := []

private theorem checkedBatch790 :
    (decide (fastSearch 0 11 [3, 2, 0, 1, 7, 6, 4, 5] = out790) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 3, 7, 6, 4, 1, 5] = out791) = true) ∧
    (decide (fastSearch 0 11 [3, 2, 0, 7, 6, 4, 1, 5] = out792) = true) ∧
    (decide (fastNext 0 [0, 2, 3, 1, 4, 6, 7, 5] = [[[0], [2, 3], [1, 4], [6], [7], [5]],
      [[0], [2, 3], [1], [4, 6], [7], [5]],
      [[0], [2], [3], [1, 4, 6], [7], [5]],
      [[0, 2], [3], [1, 4, 6], [7], [5]],
      [[0, 2, 3], [1, 4, 6], [7], [5]],
      [[0], [2, 3], [1], [4], [6, 7], [5]],
      [[0], [2], [3], [1, 4], [6, 7], [5]],
      [[0, 2, 3], [1, 4], [6, 7], [5]],
      [[0], [2], [3], [1], [4, 6, 7], [5]],
      [[0, 2], [3], [1], [4, 6, 7], [5]],
      [[0, 2, 3], [1], [4, 6, 7], [5]],
      [[0, 2], [3], [1, 4, 6, 7], [5]],
      [[0, 2, 3], [1, 4, 6, 7], [5]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 4, 1, 3, 7, 6, 5] = out794) = true) := by decide +kernel

theorem checked790 : fastSearch 0 11 [3, 2, 0, 1, 7, 6, 4, 5] = out790 :=
  of_decide_eq_true checkedBatch790.1

theorem checked791 : fastSearch 0 11 [2, 0, 3, 7, 6, 4, 1, 5] = out791 :=
  of_decide_eq_true checkedBatch790.2.1

theorem checked792 : fastSearch 0 11 [3, 2, 0, 7, 6, 4, 1, 5] = out792 :=
  of_decide_eq_true checkedBatch790.2.2.1

theorem next793 : fastNext 0 [0, 2, 3, 1, 4, 6, 7, 5] = [[[0], [2, 3], [1, 4], [6], [7], [5]], [[0], [2, 3], [1], [4, 6], [7], [5]], [[0], [2], [3], [1, 4, 6], [7], [5]], [[0, 2], [3], [1, 4, 6], [7], [5]], [[0, 2, 3], [1, 4, 6], [7], [5]], [[0], [2, 3], [1], [4], [6, 7], [5]], [[0], [2], [3], [1, 4], [6, 7], [5]], [[0, 2, 3], [1, 4], [6, 7], [5]], [[0], [2], [3], [1], [4, 6, 7], [5]], [[0, 2], [3], [1], [4, 6, 7], [5]], [[0, 2, 3], [1], [4, 6, 7], [5]], [[0, 2], [3], [1, 4, 6, 7], [5]], [[0, 2, 3], [1, 4, 6, 7], [5]]] :=
  of_decide_eq_true checkedBatch790.2.2.2.1

theorem checked794 : fastSearch 0 11 [0, 2, 4, 1, 3, 7, 6, 5] = out794 :=
  of_decide_eq_true checkedBatch790.2.2.2.2

def out795 : List Schedule := []

def out796 : List Schedule := []

def out798 : List Schedule := []

def out799 : List Schedule := []

private theorem checkedBatch795 :
    (decide (fastSearch 0 11 [0, 2, 1, 4, 7, 6, 3, 5] = out795) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 1, 4, 7, 6, 3, 5] = out796) = true) ∧
    (decide (fastNext 0 [0, 2, 1, 4, 3, 6, 7, 5] = [[[0], [2], [1, 4], [3, 6], [7], [5]],
      [[0], [2], [1, 4], [3], [6, 7], [5]],
      [[0], [2], [1], [4], [3, 6, 7], [5]],
      [[0, 2], [1], [4], [3, 6, 7], [5]]]) = true) ∧
    (decide (fastSearch 0 11 [0, 2, 6, 3, 1, 4, 7, 5] = out798) = true) ∧
    (decide (fastSearch 0 11 [2, 0, 6, 3, 1, 4, 7, 5] = out799) = true) := by decide +kernel

theorem checked795 : fastSearch 0 11 [0, 2, 1, 4, 7, 6, 3, 5] = out795 :=
  of_decide_eq_true checkedBatch795.1

theorem checked796 : fastSearch 0 11 [2, 0, 1, 4, 7, 6, 3, 5] = out796 :=
  of_decide_eq_true checkedBatch795.2.1

theorem next797 : fastNext 0 [0, 2, 1, 4, 3, 6, 7, 5] = [[[0], [2], [1, 4], [3, 6], [7], [5]], [[0], [2], [1, 4], [3], [6, 7], [5]], [[0], [2], [1], [4], [3, 6, 7], [5]], [[0, 2], [1], [4], [3, 6, 7], [5]]] :=
  of_decide_eq_true checkedBatch795.2.2.1

theorem checked798 : fastSearch 0 11 [0, 2, 6, 3, 1, 4, 7, 5] = out798 :=
  of_decide_eq_true checkedBatch795.2.2.2.1

theorem checked799 : fastSearch 0 11 [2, 0, 6, 3, 1, 4, 7, 5] = out799 :=
  of_decide_eq_true checkedBatch795.2.2.2.2

end MarkedDeterminantCoverage0
