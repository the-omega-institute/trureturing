/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction42
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction42.checked840
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out840 : List Schedule := []

def out841 : List Schedule := []

def out842 : List Schedule := []

def out843 : List Schedule := []

def out844 : List Schedule := []

private theorem checkedBatch840 :
    (decide (fastSearch 7 9 [5, 1, 0, 6, 2, 4, 3, 7] = out840) = true) ∧
    (decide (fastSearch 7 9 [1, 5, 6, 0, 2, 4, 3, 7] = out841) = true) ∧
    (decide (fastSearch 7 9 [1, 5, 0, 6, 4, 3, 2, 7] = out842) = true) ∧
    (decide (fastSearch 7 9 [5, 1, 6, 0, 4, 3, 2, 7] = out843) = true) ∧
    (decide (fastSearch 7 9 [5, 1, 6, 0, 3, 2, 7, 4] = out844) = true) := by decide +kernel

theorem checked840 : fastSearch 7 9 [5, 1, 0, 6, 2, 4, 3, 7] = out840 :=
  of_decide_eq_true checkedBatch840.1

theorem checked841 : fastSearch 7 9 [1, 5, 6, 0, 2, 4, 3, 7] = out841 :=
  of_decide_eq_true checkedBatch840.2.1

theorem checked842 : fastSearch 7 9 [1, 5, 0, 6, 4, 3, 2, 7] = out842 :=
  of_decide_eq_true checkedBatch840.2.2.1

theorem checked843 : fastSearch 7 9 [5, 1, 6, 0, 4, 3, 2, 7] = out843 :=
  of_decide_eq_true checkedBatch840.2.2.2.1

theorem checked844 : fastSearch 7 9 [5, 1, 6, 0, 3, 2, 7, 4] = out844 :=
  of_decide_eq_true checkedBatch840.2.2.2.2

def out845 : List Schedule := []

def out846 : List Schedule := []

def out847 : List Schedule := []

def out848 : List Schedule := []

private theorem checkedBatch845 :
    (decide (fastSearch 7 9 [5, 1, 6, 0, 2, 7, 4, 3] = out845) = true) ∧
    (decide (fastSearch 7 9 [5, 1, 0, 6, 7, 4, 3, 2] = out846) = true) ∧
    (decide (fastSearch 7 9 [1, 5, 6, 0, 7, 4, 3, 2] = out847) = true) ∧
    (decide (fastSearch 7 9 [5, 1, 6, 0, 7, 4, 3, 2] = out848) = true) ∧
    (decide (fastNext 7 [1, 5, 0, 6, 2, 3, 4, 7] = [[[1, 5], [0, 6], [2], [3], [4], [7]],
      [[1, 5], [0], [6], [2, 3], [4], [7]],
      [[1], [5], [0, 6], [2, 3], [4], [7]],
      [[1, 5], [0], [6], [2], [3, 4], [7]],
      [[1], [5], [0, 6], [2], [3, 4], [7]],
      [[1], [5], [0], [6], [2, 3, 4], [7]],
      [[1, 5], [0, 6], [2, 3, 4], [7]],
      [[1, 5], [0, 6], [2, 3], [4, 7]],
      [[1, 5], [0, 6], [2], [3, 4, 7]],
      [[1, 5], [0], [6], [2, 3, 4, 7]],
      [[1], [5], [0, 6], [2, 3, 4, 7]],
      [[1, 5], [0, 6], [2, 3, 4, 7]]]) = true) := by decide +kernel

theorem checked845 : fastSearch 7 9 [5, 1, 6, 0, 2, 7, 4, 3] = out845 :=
  of_decide_eq_true checkedBatch845.1

theorem checked846 : fastSearch 7 9 [5, 1, 0, 6, 7, 4, 3, 2] = out846 :=
  of_decide_eq_true checkedBatch845.2.1

theorem checked847 : fastSearch 7 9 [1, 5, 6, 0, 7, 4, 3, 2] = out847 :=
  of_decide_eq_true checkedBatch845.2.2.1

theorem checked848 : fastSearch 7 9 [5, 1, 6, 0, 7, 4, 3, 2] = out848 :=
  of_decide_eq_true checkedBatch845.2.2.2.1

theorem next849 : fastNext 7 [1, 5, 0, 6, 2, 3, 4, 7] = [[[1, 5], [0, 6], [2], [3], [4], [7]], [[1, 5], [0], [6], [2, 3], [4], [7]], [[1], [5], [0, 6], [2, 3], [4], [7]], [[1, 5], [0], [6], [2], [3, 4], [7]], [[1], [5], [0, 6], [2], [3, 4], [7]], [[1], [5], [0], [6], [2, 3, 4], [7]], [[1, 5], [0, 6], [2, 3, 4], [7]], [[1, 5], [0, 6], [2, 3], [4, 7]], [[1, 5], [0, 6], [2], [3, 4, 7]], [[1, 5], [0], [6], [2, 3, 4, 7]], [[1], [5], [0, 6], [2, 3, 4, 7]], [[1, 5], [0, 6], [2, 3, 4, 7]]] :=
  of_decide_eq_true checkedBatch845.2.2.2.2

def out850 : List Schedule := []

def out851 : List Schedule := []

def out852 : List Schedule := []

def out854 : List Schedule := []

private theorem checkedBatch850 :
    (decide (fastSearch 7 10 [1, 5, 0, 2, 6, 4, 3, 7] = out850) = true) ∧
    (decide (fastSearch 7 10 [1, 0, 5, 6, 2, 4, 3, 7] = out851) = true) ∧
    (decide (fastSearch 7 10 [1, 5, 0, 6, 2, 7, 4, 3] = out852) = true) ∧
    (decide (fastNext 7 [1, 0, 5, 2, 6, 3, 4, 7] = [[[1], [0, 5], [2, 6], [3], [4], [7]],
      [[1], [0, 5], [2], [6], [3, 4], [7]],
      [[1], [0], [5], [2, 6], [3, 4], [7]],
      [[1], [0, 5], [2, 6], [3, 4, 7]]]) = true) ∧
    (decide (fastSearch 7 11 [1, 5, 2, 0, 3, 6, 7, 4] = out854) = true) := by decide +kernel

theorem checked850 : fastSearch 7 10 [1, 5, 0, 2, 6, 4, 3, 7] = out850 :=
  of_decide_eq_true checkedBatch850.1

theorem checked851 : fastSearch 7 10 [1, 0, 5, 6, 2, 4, 3, 7] = out851 :=
  of_decide_eq_true checkedBatch850.2.1

theorem checked852 : fastSearch 7 10 [1, 5, 0, 6, 2, 7, 4, 3] = out852 :=
  of_decide_eq_true checkedBatch850.2.2.1

theorem next853 : fastNext 7 [1, 0, 5, 2, 6, 3, 4, 7] = [[[1], [0, 5], [2, 6], [3], [4], [7]], [[1], [0, 5], [2], [6], [3, 4], [7]], [[1], [0], [5], [2, 6], [3, 4], [7]], [[1], [0, 5], [2, 6], [3, 4, 7]]] :=
  of_decide_eq_true checkedBatch850.2.2.2.1

theorem checked854 : fastSearch 7 11 [1, 5, 2, 0, 3, 6, 7, 4] = out854 :=
  of_decide_eq_true checkedBatch850.2.2.2.2

def out856 : List Schedule := []

def out857 : List Schedule := []

def out858 : List Schedule := []

def out859 : List Schedule := []

private theorem checkedBatch855 :
    (decide (fastNext 7 [1, 0, 2, 5, 3, 6, 4, 7] = [[[1], [0, 2, 5], [3], [6], [4], [7]],
      [[1], [0, 2], [5], [3, 6], [4], [7]],
      [[1], [0], [2, 5], [3, 6], [4], [7]],
      [[1], [0, 2, 5], [3], [6], [4, 7]]]) = true) ∧
    (decide (fastSearch 7 12 [1, 3, 2, 0, 5, 4, 7, 6] = out856) = true) ∧
    (decide (fastSearch 7 12 [1, 0, 5, 3, 2, 4, 7, 6] = out857) = true) ∧
    (decide (fastSearch 7 12 [1, 5, 3, 2, 0, 4, 7, 6] = out858) = true) ∧
    (decide (fastSearch 7 12 [1, 3, 2, 0, 5, 7, 6, 4] = out859) = true) := by decide +kernel

theorem next855 : fastNext 7 [1, 0, 2, 5, 3, 6, 4, 7] = [[[1], [0, 2, 5], [3], [6], [4], [7]], [[1], [0, 2], [5], [3, 6], [4], [7]], [[1], [0], [2, 5], [3, 6], [4], [7]], [[1], [0, 2, 5], [3], [6], [4, 7]]] :=
  of_decide_eq_true checkedBatch855.1

theorem checked856 : fastSearch 7 12 [1, 3, 2, 0, 5, 4, 7, 6] = out856 :=
  of_decide_eq_true checkedBatch855.2.1

theorem checked857 : fastSearch 7 12 [1, 0, 5, 3, 2, 4, 7, 6] = out857 :=
  of_decide_eq_true checkedBatch855.2.2.1

theorem checked858 : fastSearch 7 12 [1, 5, 3, 2, 0, 4, 7, 6] = out858 :=
  of_decide_eq_true checkedBatch855.2.2.2.1

theorem checked859 : fastSearch 7 12 [1, 3, 2, 0, 5, 7, 6, 4] = out859 :=
  of_decide_eq_true checkedBatch855.2.2.2.2

end MarkedDeterminantCoverage7
