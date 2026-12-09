/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction39
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction39.checked780
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out780 : List Schedule := []

def out781 : List Schedule := []

def out782 : List Schedule := []

def out784 : List Schedule := []

private theorem checkedBatch780 :
    (decide (fastSearch 7 11 [2, 1, 0, 5, 7, 6, 4, 3] = out780) = true) ∧
    (decide (fastSearch 7 11 [1, 2, 5, 0, 7, 6, 4, 3] = out781) = true) ∧
    (decide (fastSearch 7 11 [2, 1, 5, 0, 7, 6, 4, 3] = out782) = true) ∧
    (decide (fastNext 7 [1, 2, 0, 5, 3, 4, 6, 7] = [[[1, 2], [0, 5], [3], [4], [6], [7]],
      [[1, 2], [0], [5], [3, 4], [6], [7]],
      [[1], [2], [0, 5], [3, 4], [6], [7]],
      [[1, 2], [0], [5], [3], [4, 6], [7]],
      [[1], [2], [0, 5], [3], [4, 6], [7]],
      [[1], [2], [0], [5], [3, 4, 6], [7]],
      [[1, 2], [0, 5], [3, 4, 6], [7]],
      [[1, 2], [0, 5], [3, 4], [6, 7]],
      [[1, 2], [0, 5], [3], [4, 6, 7]],
      [[1, 2], [0], [5], [3, 4, 6, 7]],
      [[1], [2], [0, 5], [3, 4, 6, 7]],
      [[1, 2], [0, 5], [3, 4, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [5, 1, 3, 0, 4, 2, 6, 7] = out784) = true) := by decide +kernel

theorem checked780 : fastSearch 7 11 [2, 1, 0, 5, 7, 6, 4, 3] = out780 :=
  of_decide_eq_true checkedBatch780.1

theorem checked781 : fastSearch 7 11 [1, 2, 5, 0, 7, 6, 4, 3] = out781 :=
  of_decide_eq_true checkedBatch780.2.1

theorem checked782 : fastSearch 7 11 [2, 1, 5, 0, 7, 6, 4, 3] = out782 :=
  of_decide_eq_true checkedBatch780.2.2.1

theorem next783 : fastNext 7 [1, 2, 0, 5, 3, 4, 6, 7] = [[[1, 2], [0, 5], [3], [4], [6], [7]], [[1, 2], [0], [5], [3, 4], [6], [7]], [[1], [2], [0, 5], [3, 4], [6], [7]], [[1, 2], [0], [5], [3], [4, 6], [7]], [[1], [2], [0, 5], [3], [4, 6], [7]], [[1], [2], [0], [5], [3, 4, 6], [7]], [[1, 2], [0, 5], [3, 4, 6], [7]], [[1, 2], [0, 5], [3, 4], [6, 7]], [[1, 2], [0, 5], [3], [4, 6, 7]], [[1, 2], [0], [5], [3, 4, 6, 7]], [[1], [2], [0, 5], [3, 4, 6, 7]], [[1, 2], [0, 5], [3, 4, 6, 7]]] :=
  of_decide_eq_true checkedBatch780.2.2.2.1

theorem checked784 : fastSearch 7 10 [5, 1, 3, 0, 4, 2, 6, 7] = out784 :=
  of_decide_eq_true checkedBatch780.2.2.2.2

def out785 : List Schedule := []

def out786 : List Schedule := []

def out787 : List Schedule := []

def out788 : List Schedule := []

def out789 : List Schedule := []

private theorem checkedBatch785 :
    (decide (fastSearch 7 10 [5, 1, 0, 4, 3, 2, 6, 7] = out785) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 4, 3, 0, 2, 6, 7] = out786) = true) ∧
    (decide (fastSearch 7 10 [5, 1, 0, 3, 4, 6, 2, 7] = out787) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 3, 0, 4, 6, 2, 7] = out788) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 0, 4, 3, 6, 2, 7] = out789) = true) := by decide +kernel

theorem checked785 : fastSearch 7 10 [5, 1, 0, 4, 3, 2, 6, 7] = out785 :=
  of_decide_eq_true checkedBatch785.1

theorem checked786 : fastSearch 7 10 [1, 5, 4, 3, 0, 2, 6, 7] = out786 :=
  of_decide_eq_true checkedBatch785.2.1

theorem checked787 : fastSearch 7 10 [5, 1, 0, 3, 4, 6, 2, 7] = out787 :=
  of_decide_eq_true checkedBatch785.2.2.1

theorem checked788 : fastSearch 7 10 [1, 5, 3, 0, 4, 6, 2, 7] = out788 :=
  of_decide_eq_true checkedBatch785.2.2.2.1

theorem checked789 : fastSearch 7 10 [1, 5, 0, 4, 3, 6, 2, 7] = out789 :=
  of_decide_eq_true checkedBatch785.2.2.2.2

def out790 : List Schedule := []

def out791 : List Schedule := []

def out792 : List Schedule := []

def out793 : List Schedule := []

def out794 : List Schedule := []

private theorem checkedBatch790 :
    (decide (fastSearch 7 10 [5, 1, 4, 3, 0, 6, 2, 7] = out790) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 4, 3, 0, 2, 7, 6] = out791) = true) ∧
    (decide (fastSearch 7 10 [5, 1, 3, 0, 4, 7, 6, 2] = out792) = true) ∧
    (decide (fastSearch 7 10 [5, 1, 0, 4, 3, 7, 6, 2] = out793) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 4, 3, 0, 7, 6, 2] = out794) = true) := by decide +kernel

theorem checked790 : fastSearch 7 10 [5, 1, 4, 3, 0, 6, 2, 7] = out790 :=
  of_decide_eq_true checkedBatch790.1

theorem checked791 : fastSearch 7 10 [1, 5, 4, 3, 0, 2, 7, 6] = out791 :=
  of_decide_eq_true checkedBatch790.2.1

theorem checked792 : fastSearch 7 10 [5, 1, 3, 0, 4, 7, 6, 2] = out792 :=
  of_decide_eq_true checkedBatch790.2.2.1

theorem checked793 : fastSearch 7 10 [5, 1, 0, 4, 3, 7, 6, 2] = out793 :=
  of_decide_eq_true checkedBatch790.2.2.2.1

theorem checked794 : fastSearch 7 10 [1, 5, 4, 3, 0, 7, 6, 2] = out794 :=
  of_decide_eq_true checkedBatch790.2.2.2.2

def out795 : List Schedule := []

def out797 : List Schedule := []

def out798 : List Schedule := []

def out799 : List Schedule := []

private theorem checkedBatch795 :
    (decide (fastSearch 7 10 [5, 1, 4, 3, 0, 7, 6, 2] = out795) = true) ∧
    (decide (fastNext 7 [1, 5, 0, 3, 4, 2, 6, 7] = [[[1, 5], [0, 3], [4], [2], [6], [7]],
      [[1, 5], [0], [3, 4], [2], [6], [7]],
      [[1], [5], [0, 3, 4], [2], [6], [7]],
      [[1, 5], [0], [3], [4], [2, 6], [7]],
      [[1], [5], [0, 3], [4], [2, 6], [7]],
      [[1], [5], [0], [3, 4], [2, 6], [7]],
      [[1, 5], [0, 3, 4], [2, 6], [7]],
      [[1], [5], [0, 3, 4], [2], [6, 7]],
      [[1, 5], [0, 3], [4], [2, 6, 7]],
      [[1, 5], [0], [3, 4], [2, 6, 7]],
      [[1], [5], [0, 3, 4], [2, 6, 7]],
      [[1, 5], [0, 3, 4], [2, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [5, 1, 3, 0, 2, 6, 4, 7] = out797) = true) ∧
    (decide (fastSearch 7 10 [5, 1, 0, 3, 6, 2, 4, 7] = out798) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 3, 0, 6, 2, 4, 7] = out799) = true) := by decide +kernel

theorem checked795 : fastSearch 7 10 [5, 1, 4, 3, 0, 7, 6, 2] = out795 :=
  of_decide_eq_true checkedBatch795.1

theorem next796 : fastNext 7 [1, 5, 0, 3, 4, 2, 6, 7] = [[[1, 5], [0, 3], [4], [2], [6], [7]], [[1, 5], [0], [3, 4], [2], [6], [7]], [[1], [5], [0, 3, 4], [2], [6], [7]], [[1, 5], [0], [3], [4], [2, 6], [7]], [[1], [5], [0, 3], [4], [2, 6], [7]], [[1], [5], [0], [3, 4], [2, 6], [7]], [[1, 5], [0, 3, 4], [2, 6], [7]], [[1], [5], [0, 3, 4], [2], [6, 7]], [[1, 5], [0, 3], [4], [2, 6, 7]], [[1, 5], [0], [3, 4], [2, 6, 7]], [[1], [5], [0, 3, 4], [2, 6, 7]], [[1, 5], [0, 3, 4], [2, 6, 7]]] :=
  of_decide_eq_true checkedBatch795.2.1

theorem checked797 : fastSearch 7 10 [5, 1, 3, 0, 2, 6, 4, 7] = out797 :=
  of_decide_eq_true checkedBatch795.2.2.1

theorem checked798 : fastSearch 7 10 [5, 1, 0, 3, 6, 2, 4, 7] = out798 :=
  of_decide_eq_true checkedBatch795.2.2.2.1

theorem checked799 : fastSearch 7 10 [1, 5, 3, 0, 6, 2, 4, 7] = out799 :=
  of_decide_eq_true checkedBatch795.2.2.2.2

end MarkedDeterminantCoverage7
