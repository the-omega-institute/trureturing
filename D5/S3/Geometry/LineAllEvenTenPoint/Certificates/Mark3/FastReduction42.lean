/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction42
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction42.checked840
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out840 : List Schedule := []

def out841 : List Schedule := []

def out842 : List Schedule := []

def out843 : List Schedule := []

private theorem checkedBatch840 :
    (decide (fastSearch 3 9 [2, 4, 3, 0, 7, 6, 5, 1] = out840) = true) ∧
    (decide (fastSearch 3 9 [2, 4, 0, 7, 3, 6, 5, 1] = out841) = true) ∧
    (decide (fastSearch 3 9 [2, 4, 7, 3, 0, 6, 5, 1] = out842) = true) ∧
    (decide (fastSearch 3 9 [4, 2, 7, 3, 0, 6, 5, 1] = out843) = true) ∧
    (decide (fastNext 3 [2, 4, 0, 3, 7, 1, 5, 6] = [[[2], [4], [0, 3, 7], [1], [5], [6]],
      [[2, 4], [0], [3], [7], [1, 5], [6]],
      [[2, 4], [0, 3, 7], [1, 5], [6]],
      [[2, 4], [0], [3], [7], [1], [5, 6]],
      [[2, 4], [0, 3, 7], [1], [5, 6]],
      [[2], [4], [0], [3], [7], [1, 5, 6]],
      [[2], [4], [0, 3], [7], [1, 5, 6]],
      [[2], [4], [0], [3, 7], [1, 5, 6]],
      [[2], [4], [0, 3, 7], [1, 5, 6]],
      [[2, 4], [0, 3, 7], [1, 5, 6]]]) = true) := by decide +kernel

theorem checked840 : fastSearch 3 9 [2, 4, 3, 0, 7, 6, 5, 1] = out840 :=
  of_decide_eq_true checkedBatch840.1

theorem checked841 : fastSearch 3 9 [2, 4, 0, 7, 3, 6, 5, 1] = out841 :=
  of_decide_eq_true checkedBatch840.2.1

theorem checked842 : fastSearch 3 9 [2, 4, 7, 3, 0, 6, 5, 1] = out842 :=
  of_decide_eq_true checkedBatch840.2.2.1

theorem checked843 : fastSearch 3 9 [4, 2, 7, 3, 0, 6, 5, 1] = out843 :=
  of_decide_eq_true checkedBatch840.2.2.2.1

theorem next844 : fastNext 3 [2, 4, 0, 3, 7, 1, 5, 6] = [[[2], [4], [0, 3, 7], [1], [5], [6]], [[2, 4], [0], [3], [7], [1, 5], [6]], [[2, 4], [0, 3, 7], [1, 5], [6]], [[2, 4], [0], [3], [7], [1], [5, 6]], [[2, 4], [0, 3, 7], [1], [5, 6]], [[2], [4], [0], [3], [7], [1, 5, 6]], [[2], [4], [0, 3], [7], [1, 5, 6]], [[2], [4], [0], [3, 7], [1, 5, 6]], [[2], [4], [0, 3, 7], [1, 5, 6]], [[2, 4], [0, 3, 7], [1, 5, 6]]] :=
  of_decide_eq_true checkedBatch840.2.2.2.2

def out845 : List Schedule := []

def out847 : List Schedule := [[[[4], [0, 2], [3], [7], [1, 5], [6]], [[4], [2], [0, 3, 7], [5], [1], [6]], [[4], [2, 7], [3], [0, 5], [1], [6]], [[4], [7], [2], [3, 5], [0, 1, 6]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[4], [0], [2], [3, 7], [1, 5, 6]], [[4], [0, 2, 7], [3], [6], [5], [1]], [[4], [7], [2], [0, 3, 6], [5], [1]], [[4, 7], [2, 6], [3], [0], [5], [1]], [[7], [4, 6], [2], [3], [0, 5], [1]], [[7], [6], [4], [2, 3, 5], [0], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

def out848 : List Schedule := []

def out849 : List Schedule := []

private theorem checkedBatch845 :
    (decide (fastSearch 3 10 [2, 0, 4, 3, 7, 1, 6, 5] = out845) = true) ∧
    (decide (fastNext 3 [2, 0, 4, 3, 1, 7, 5, 6] = [[[2], [0, 4], [3], [1, 7], [5], [6]],
      [[2], [0, 4], [3], [1], [7], [5, 6]],
      [[2], [0], [4], [3], [1, 7], [5, 6]]]) = true) ∧
    (decide (fastSearch 3 10 [4, 0, 2, 3, 7, 1, 5, 6] = out847) = true) ∧
    (decide (fastSearch 3 10 [0, 4, 2, 3, 7, 1, 6, 5] = out848) = true) ∧
    (decide (fastSearch 3 10 [4, 0, 3, 2, 7, 1, 6, 5] = out849) = true) := by decide +kernel

theorem checked845 : fastSearch 3 10 [2, 0, 4, 3, 7, 1, 6, 5] = out845 :=
  of_decide_eq_true checkedBatch845.1

theorem next846 : fastNext 3 [2, 0, 4, 3, 1, 7, 5, 6] = [[[2], [0, 4], [3], [1, 7], [5], [6]], [[2], [0, 4], [3], [1], [7], [5, 6]], [[2], [0], [4], [3], [1, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch845.2.1

theorem checked847 : fastSearch 3 10 [4, 0, 2, 3, 7, 1, 5, 6] = out847 :=
  of_decide_eq_true checkedBatch845.2.2.1

theorem checked848 : fastSearch 3 10 [0, 4, 2, 3, 7, 1, 6, 5] = out848 :=
  of_decide_eq_true checkedBatch845.2.2.2.1

theorem checked849 : fastSearch 3 10 [4, 0, 3, 2, 7, 1, 6, 5] = out849 :=
  of_decide_eq_true checkedBatch845.2.2.2.2

def out851 : List Schedule := [[[[0, 2, 4], [3], [7], [5], [1], [6]], [[4], [2], [0, 3, 7], [5], [1], [6]], [[4], [2, 7], [3], [0, 5], [1], [6]], [[4], [7], [2], [3, 5], [0, 1, 6]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[0, 2, 4], [3, 7], [5], [1], [6]], [[4], [2], [0, 7], [3], [5], [1, 6]], [[4], [2, 7], [0], [3], [5, 6], [1]], [[4], [7], [2], [0, 3, 6], [5], [1]], [[4, 7], [2, 6], [3], [0], [5], [1]], [[7], [4, 6], [2], [3], [0, 5], [1]], [[7], [6], [4], [2, 3, 5], [0], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]], [[[0], [2, 4], [3], [7], [5], [1, 6]], [[0], [4], [2, 3, 7], [5], [6], [1]], [[0, 4], [7], [3], [2, 5], [6], [1]], [[4], [0, 7], [3], [5], [2, 6], [1]], [[4, 7], [0, 3, 5, 6], [2], [1]], [[7], [4, 6], [5], [3], [0, 2], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

def out852 : List Schedule := [[[[4], [2], [0, 3, 7], [5], [1], [6]], [[4], [2, 7], [3], [0, 5], [1], [6]], [[4], [7], [2], [3, 5], [0, 1, 6]], [[4, 7], [2, 5], [3], [6], [1], [0]], [[7], [4], [5], [2, 3, 6], [1], [0]], [[7], [4, 5, 6], [3], [2], [1], [0]]]]

def out854 : List Schedule := [[[[2], [0, 5], [4], [3], [1, 7], [6]], [[2], [5], [0, 4], [3], [7], [1, 6]], [[2], [5], [4], [0, 3, 7], [6], [1]], [[2, 5], [4], [7], [3], [0, 6], [1]], [[5], [2, 4, 7], [3], [6], [0], [1]], [[5], [7], [4], [2, 3, 6], [0], [1]], [[5, 7], [4, 6], [3], [2], [0], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]]]

private theorem checkedBatch850 :
    (decide (fastNext 3 [0, 4, 2, 3, 1, 7, 5, 6] = [[[0, 4], [2], [3], [1, 7], [5], [6]],
      [[0, 4], [2], [3], [1], [7], [5, 6]],
      [[0], [4], [2], [3], [1, 7], [5, 6]],
      [[0, 4], [2, 3], [1, 7], [5, 6]]]) = true) ∧
    (decide (fastSearch 3 11 [0, 2, 4, 3, 7, 5, 1, 6] = out851) = true) ∧
    (decide (fastSearch 3 11 [4, 2, 0, 3, 7, 5, 1, 6] = out852) = true) ∧
    (decide (fastNext 3 [0, 2, 4, 3, 1, 5, 7, 6] = [[[0, 2, 4], [3], [1], [5], [7], [6]],
      [[0, 2], [4], [3], [1, 5], [7], [6]],
      [[0], [2, 4], [3], [1, 5], [7], [6]],
      [[0, 2], [4], [3], [1], [5, 7], [6]],
      [[0], [2, 4], [3], [1], [5, 7], [6]],
      [[0], [2], [4], [3], [1, 5, 7], [6]],
      [[0, 2, 4], [3], [1, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 3 12 [2, 0, 5, 4, 3, 1, 7, 6] = out854) = true) := by decide +kernel

theorem next850 : fastNext 3 [0, 4, 2, 3, 1, 7, 5, 6] = [[[0, 4], [2], [3], [1, 7], [5], [6]], [[0, 4], [2], [3], [1], [7], [5, 6]], [[0], [4], [2], [3], [1, 7], [5, 6]], [[0, 4], [2, 3], [1, 7], [5, 6]]] :=
  of_decide_eq_true checkedBatch850.1

theorem checked851 : fastSearch 3 11 [0, 2, 4, 3, 7, 5, 1, 6] = out851 :=
  of_decide_eq_true checkedBatch850.2.1

theorem checked852 : fastSearch 3 11 [4, 2, 0, 3, 7, 5, 1, 6] = out852 :=
  of_decide_eq_true checkedBatch850.2.2.1

theorem next853 : fastNext 3 [0, 2, 4, 3, 1, 5, 7, 6] = [[[0, 2, 4], [3], [1], [5], [7], [6]], [[0, 2], [4], [3], [1, 5], [7], [6]], [[0], [2, 4], [3], [1, 5], [7], [6]], [[0, 2], [4], [3], [1], [5, 7], [6]], [[0], [2, 4], [3], [1], [5, 7], [6]], [[0], [2], [4], [3], [1, 5, 7], [6]], [[0, 2, 4], [3], [1, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch850.2.2.2.1

theorem checked854 : fastSearch 3 12 [2, 0, 5, 4, 3, 1, 7, 6] = out854 :=
  of_decide_eq_true checkedBatch850.2.2.2.2

def out855 : List Schedule := []

def out856 : List Schedule := [[[[2], [0], [1, 3, 7], [4], [6], [5]], [[2], [0], [7], [3], [1, 4, 6], [5]], [[2], [0, 7], [3], [6], [4], [1, 5]], [[2], [7], [0, 3, 6], [4], [5], [1]], [[2, 7], [6], [3], [0, 4], [5], [1]], [[7], [2, 6], [3], [4], [0, 5], [1]], [[7], [6], [2, 3, 4, 5], [0, 1]]]]

def out857 : List Schedule := []

def out858 : List Schedule := [[[[2], [0, 7], [4], [3], [1, 6], [5]], [[2], [7], [0, 4], [3], [6], [1, 5]], [[2], [7], [4], [0, 3, 6], [5], [1]], [[2, 7], [4], [6], [3], [0, 5], [1]], [[7], [2, 4, 6], [3], [5], [0], [1]], [[7], [6], [4], [2, 3, 5], [0], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

def out859 : List Schedule := []

private theorem checkedBatch855 :
    (decide (fastSearch 3 11 [2, 7, 4, 3, 1, 0, 5, 6] = out855) = true) ∧
    (decide (fastSearch 3 11 [2, 0, 1, 3, 7, 4, 6, 5] = out856) = true) ∧
    (decide (fastSearch 3 11 [2, 3, 1, 0, 7, 4, 6, 5] = out857) = true) ∧
    (decide (fastSearch 3 11 [2, 0, 7, 4, 3, 1, 6, 5] = out858) = true) ∧
    (decide (fastSearch 3 11 [2, 7, 4, 3, 1, 0, 6, 5] = out859) = true) := by decide +kernel

theorem checked855 : fastSearch 3 11 [2, 7, 4, 3, 1, 0, 5, 6] = out855 :=
  of_decide_eq_true checkedBatch855.1

theorem checked856 : fastSearch 3 11 [2, 0, 1, 3, 7, 4, 6, 5] = out856 :=
  of_decide_eq_true checkedBatch855.2.1

theorem checked857 : fastSearch 3 11 [2, 3, 1, 0, 7, 4, 6, 5] = out857 :=
  of_decide_eq_true checkedBatch855.2.2.1

theorem checked858 : fastSearch 3 11 [2, 0, 7, 4, 3, 1, 6, 5] = out858 :=
  of_decide_eq_true checkedBatch855.2.2.2.1

theorem checked859 : fastSearch 3 11 [2, 7, 4, 3, 1, 0, 6, 5] = out859 :=
  of_decide_eq_true checkedBatch855.2.2.2.2

end MarkedDeterminantCoverage3
