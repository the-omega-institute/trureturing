/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction42
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction42.checked840
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out840 : List Schedule := []

def out841 : List Schedule := []

def out842 : List Schedule := []

def out843 : List Schedule := []

def out844 : List Schedule := []

private theorem checkedBatch840 :
    (decide (fastSearch 0 9 [0, 3, 6, 4, 1, 5, 7, 2] = out840) = true) ∧
    (decide (fastSearch 0 9 [6, 4, 3, 0, 1, 5, 7, 2] = out841) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 4, 6, 5, 1, 7, 2] = out842) = true) ∧
    (decide (fastSearch 0 9 [4, 3, 0, 6, 5, 1, 7, 2] = out843) = true) ∧
    (decide (fastSearch 0 9 [3, 0, 6, 4, 5, 1, 7, 2] = out844) = true) := by decide +kernel

theorem checked840 : fastSearch 0 9 [0, 3, 6, 4, 1, 5, 7, 2] = out840 :=
  of_decide_eq_true checkedBatch840.1

theorem checked841 : fastSearch 0 9 [6, 4, 3, 0, 1, 5, 7, 2] = out841 :=
  of_decide_eq_true checkedBatch840.2.1

theorem checked842 : fastSearch 0 9 [0, 3, 4, 6, 5, 1, 7, 2] = out842 :=
  of_decide_eq_true checkedBatch840.2.2.1

theorem checked843 : fastSearch 0 9 [4, 3, 0, 6, 5, 1, 7, 2] = out843 :=
  of_decide_eq_true checkedBatch840.2.2.2.1

theorem checked844 : fastSearch 0 9 [3, 0, 6, 4, 5, 1, 7, 2] = out844 :=
  of_decide_eq_true checkedBatch840.2.2.2.2

def out845 : List Schedule := []

def out846 : List Schedule := []

def out848 : List Schedule := []

def out849 : List Schedule := []

private theorem checkedBatch845 :
    (decide (fastSearch 0 9 [0, 6, 4, 3, 5, 1, 7, 2] = out845) = true) ∧
    (decide (fastSearch 0 9 [6, 4, 3, 0, 5, 1, 7, 2] = out846) = true) ∧
    (decide (fastNext 0 [0, 3, 4, 6, 1, 5, 2, 7] = [[[0], [3, 4, 6], [1], [5], [2], [7]],
      [[0], [3, 4], [6], [1, 5], [2], [7]],
      [[0], [3], [4, 6], [1, 5], [2], [7]],
      [[0, 3, 4, 6], [1, 5], [2], [7]],
      [[0], [3, 4], [6], [1], [5], [2, 7]],
      [[0], [3], [4, 6], [1], [5], [2, 7]],
      [[0, 3, 4, 6], [1], [5], [2, 7]],
      [[0], [3], [4], [6], [1, 5], [2, 7]],
      [[0, 3, 4], [6], [1, 5], [2, 7]],
      [[0, 3], [4, 6], [1, 5], [2, 7]],
      [[0], [3, 4, 6], [1, 5], [2, 7]],
      [[0, 3, 4, 6], [1, 5], [2, 7]]]) = true) ∧
    (decide (fastSearch 0 10 [4, 3, 0, 6, 1, 5, 2, 7] = out848) = true) ∧
    (decide (fastSearch 0 10 [0, 4, 3, 1, 6, 2, 7, 5] = out849) = true) := by decide +kernel

theorem checked845 : fastSearch 0 9 [0, 6, 4, 3, 5, 1, 7, 2] = out845 :=
  of_decide_eq_true checkedBatch845.1

theorem checked846 : fastSearch 0 9 [6, 4, 3, 0, 5, 1, 7, 2] = out846 :=
  of_decide_eq_true checkedBatch845.2.1

theorem next847 : fastNext 0 [0, 3, 4, 6, 1, 5, 2, 7] = [[[0], [3, 4, 6], [1], [5], [2], [7]], [[0], [3, 4], [6], [1, 5], [2], [7]], [[0], [3], [4, 6], [1, 5], [2], [7]], [[0, 3, 4, 6], [1, 5], [2], [7]], [[0], [3, 4], [6], [1], [5], [2, 7]], [[0], [3], [4, 6], [1], [5], [2, 7]], [[0, 3, 4, 6], [1], [5], [2, 7]], [[0], [3], [4], [6], [1, 5], [2, 7]], [[0, 3, 4], [6], [1, 5], [2, 7]], [[0, 3], [4, 6], [1, 5], [2, 7]], [[0], [3, 4, 6], [1, 5], [2, 7]], [[0, 3, 4, 6], [1, 5], [2, 7]]] :=
  of_decide_eq_true checkedBatch845.2.2.1

theorem checked848 : fastSearch 0 10 [4, 3, 0, 6, 1, 5, 2, 7] = out848 :=
  of_decide_eq_true checkedBatch845.2.2.2.1

theorem checked849 : fastSearch 0 10 [0, 4, 3, 1, 6, 2, 7, 5] = out849 :=
  of_decide_eq_true checkedBatch845.2.2.2.2

def out850 : List Schedule := []

def out851 : List Schedule := []

def out852 : List Schedule := []

def out853 : List Schedule := []

def out854 : List Schedule := []

private theorem checkedBatch850 :
    (decide (fastSearch 0 9 [0, 6, 4, 3, 1, 2, 7, 5] = out850) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 3, 6, 2, 1, 7, 5] = out851) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 6, 4, 2, 1, 7, 5] = out852) = true) ∧
    (decide (fastSearch 0 9 [6, 4, 3, 0, 2, 1, 7, 5] = out853) = true) ∧
    (decide (fastSearch 0 9 [0, 4, 3, 6, 1, 7, 2, 5] = out854) = true) := by decide +kernel

theorem checked850 : fastSearch 0 9 [0, 6, 4, 3, 1, 2, 7, 5] = out850 :=
  of_decide_eq_true checkedBatch850.1

theorem checked851 : fastSearch 0 9 [0, 4, 3, 6, 2, 1, 7, 5] = out851 :=
  of_decide_eq_true checkedBatch850.2.1

theorem checked852 : fastSearch 0 9 [0, 3, 6, 4, 2, 1, 7, 5] = out852 :=
  of_decide_eq_true checkedBatch850.2.2.1

theorem checked853 : fastSearch 0 9 [6, 4, 3, 0, 2, 1, 7, 5] = out853 :=
  of_decide_eq_true checkedBatch850.2.2.2.1

theorem checked854 : fastSearch 0 9 [0, 4, 3, 6, 1, 7, 2, 5] = out854 :=
  of_decide_eq_true checkedBatch850.2.2.2.2

def out855 : List Schedule := []

def out856 : List Schedule := []

def out857 : List Schedule := []

def out858 : List Schedule := []

def out859 : List Schedule := []

private theorem checkedBatch855 :
    (decide (fastSearch 0 9 [0, 3, 6, 4, 1, 7, 2, 5] = out855) = true) ∧
    (decide (fastSearch 0 9 [6, 4, 3, 0, 1, 7, 2, 5] = out856) = true) ∧
    (decide (fastSearch 0 9 [0, 3, 4, 6, 7, 2, 1, 5] = out857) = true) ∧
    (decide (fastSearch 0 9 [3, 0, 4, 6, 7, 2, 1, 5] = out858) = true) ∧
    (decide (fastSearch 0 9 [4, 3, 0, 6, 7, 2, 1, 5] = out859) = true) := by decide +kernel

theorem checked855 : fastSearch 0 9 [0, 3, 6, 4, 1, 7, 2, 5] = out855 :=
  of_decide_eq_true checkedBatch855.1

theorem checked856 : fastSearch 0 9 [6, 4, 3, 0, 1, 7, 2, 5] = out856 :=
  of_decide_eq_true checkedBatch855.2.1

theorem checked857 : fastSearch 0 9 [0, 3, 4, 6, 7, 2, 1, 5] = out857 :=
  of_decide_eq_true checkedBatch855.2.2.1

theorem checked858 : fastSearch 0 9 [3, 0, 4, 6, 7, 2, 1, 5] = out858 :=
  of_decide_eq_true checkedBatch855.2.2.2.1

theorem checked859 : fastSearch 0 9 [4, 3, 0, 6, 7, 2, 1, 5] = out859 :=
  of_decide_eq_true checkedBatch855.2.2.2.2

end MarkedDeterminantCoverage0
