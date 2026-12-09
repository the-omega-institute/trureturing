/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction43
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction43.checked860
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out860 : List Schedule := []

def out861 : List Schedule := []

def out862 : List Schedule := []

def out864 : List Schedule := [[[[2, 5], [3], [0], [4], [1, 7], [6]], [[5], [2], [3], [0, 4, 7], [1], [6]], [[5], [2], [3, 7], [4], [0], [1, 6]], [[5], [2, 7], [3], [4], [0, 6], [1]], [[5, 7], [2, 3, 4, 6], [0], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]]]

private theorem checkedBatch860 :
    (decide (fastSearch 4 12 [1, 2, 0, 7, 5, 4, 3, 6] = out860) = true) ∧
    (decide (fastSearch 4 12 [1, 0, 7, 5, 4, 3, 2, 6] = out861) = true) ∧
    (decide (fastSearch 4 12 [1, 7, 5, 4, 3, 2, 0, 6] = out862) = true) ∧
    (decide (fastNext 4 [1, 0, 2, 3, 4, 5, 7, 6] = [[[1], [0, 2, 3], [4], [5], [7], [6]],
      [[1], [0, 2, 3], [4, 5], [7], [6]],
      [[1], [0], [2], [3, 4, 5], [7], [6]],
      [[1], [0, 2, 3, 4, 5], [7], [6]],
      [[1], [0, 2], [3], [4], [5, 7], [6]],
      [[1], [0], [2, 3], [4], [5, 7], [6]],
      [[1], [0, 2, 3, 4], [5, 7], [6]],
      [[1], [0, 2, 3], [4, 5, 7], [6]],
      [[1], [0, 2], [3, 4, 5, 7], [6]],
      [[1], [0], [2, 3, 4, 5, 7], [6]],
      [[1], [0, 2, 3, 4, 5, 7], [6]]]) = true) ∧
    (decide (fastSearch 4 10 [2, 5, 3, 0, 4, 1, 7, 6] = out864) = true) := by decide +kernel

theorem checked860 : fastSearch 4 12 [1, 2, 0, 7, 5, 4, 3, 6] = out860 :=
  of_decide_eq_true checkedBatch860.1

theorem checked861 : fastSearch 4 12 [1, 0, 7, 5, 4, 3, 2, 6] = out861 :=
  of_decide_eq_true checkedBatch860.2.1

theorem checked862 : fastSearch 4 12 [1, 7, 5, 4, 3, 2, 0, 6] = out862 :=
  of_decide_eq_true checkedBatch860.2.2.1

theorem next863 : fastNext 4 [1, 0, 2, 3, 4, 5, 7, 6] = [[[1], [0, 2, 3], [4], [5], [7], [6]], [[1], [0, 2, 3], [4, 5], [7], [6]], [[1], [0], [2], [3, 4, 5], [7], [6]], [[1], [0, 2, 3, 4, 5], [7], [6]], [[1], [0, 2], [3], [4], [5, 7], [6]], [[1], [0], [2, 3], [4], [5, 7], [6]], [[1], [0, 2, 3, 4], [5, 7], [6]], [[1], [0, 2, 3], [4, 5, 7], [6]], [[1], [0, 2], [3, 4, 5, 7], [6]], [[1], [0], [2, 3, 4, 5, 7], [6]], [[1], [0, 2, 3, 4, 5, 7], [6]]] :=
  of_decide_eq_true checkedBatch860.2.2.2.1

theorem checked864 : fastSearch 4 10 [2, 5, 3, 0, 4, 1, 7, 6] = out864 :=
  of_decide_eq_true checkedBatch860.2.2.2.2

def out865 : List Schedule := []

def out866 : List Schedule := []

def out867 : List Schedule := []

def out868 : List Schedule := []

private theorem checkedBatch865 :
    (decide (fastSearch 4 9 [3, 2, 5, 0, 4, 7, 1, 6] = out865) = true) ∧
    (decide (fastSearch 4 9 [3, 2, 0, 5, 4, 7, 6, 1] = out866) = true) ∧
    (decide (fastSearch 4 9 [2, 3, 5, 0, 4, 7, 6, 1] = out867) = true) ∧
    (decide (fastSearch 4 9 [3, 2, 5, 0, 7, 4, 6, 1] = out868) = true) ∧
    (decide (fastNext 4 [2, 3, 0, 5, 4, 7, 1, 6] = [[[2, 3], [0, 5], [4], [7], [1], [6]],
      [[2, 3], [0], [5], [4], [7], [1, 6]],
      [[2], [3], [0, 5], [4], [7], [1, 6]],
      [[2, 3], [0, 5], [4, 7], [1, 6]]]) = true) := by decide +kernel

theorem checked865 : fastSearch 4 9 [3, 2, 5, 0, 4, 7, 1, 6] = out865 :=
  of_decide_eq_true checkedBatch865.1

theorem checked866 : fastSearch 4 9 [3, 2, 0, 5, 4, 7, 6, 1] = out866 :=
  of_decide_eq_true checkedBatch865.2.1

theorem checked867 : fastSearch 4 9 [2, 3, 5, 0, 4, 7, 6, 1] = out867 :=
  of_decide_eq_true checkedBatch865.2.2.1

theorem checked868 : fastSearch 4 9 [3, 2, 5, 0, 7, 4, 6, 1] = out868 :=
  of_decide_eq_true checkedBatch865.2.2.2.1

theorem next869 : fastNext 4 [2, 3, 0, 5, 4, 7, 1, 6] = [[[2, 3], [0, 5], [4], [7], [1], [6]], [[2, 3], [0], [5], [4], [7], [1, 6]], [[2], [3], [0, 5], [4], [7], [1, 6]], [[2, 3], [0, 5], [4, 7], [1, 6]]] :=
  of_decide_eq_true checkedBatch865.2.2.2.2

def out870 : List Schedule := []

def out872 : List Schedule := []

def out873 : List Schedule := []

def out874 : List Schedule := []

private theorem checkedBatch870 :
    (decide (fastSearch 4 10 [2, 0, 5, 3, 4, 7, 1, 6] = out870) = true) ∧
    (decide (fastNext 4 [2, 0, 3, 5, 4, 1, 7, 6] = [[[2], [0, 3, 5], [4], [1], [7], [6]],
      [[2], [0, 3], [5], [4], [1, 7], [6]],
      [[2], [0], [3, 5], [4], [1, 7], [6]]]) = true) ∧
    (decide (fastSearch 4 10 [3, 2, 1, 0, 4, 7, 5, 6] = out872) = true) ∧
    (decide (fastSearch 4 9 [3, 2, 7, 0, 4, 1, 5, 6] = out873) = true) ∧
    (decide (fastSearch 4 9 [3, 2, 0, 7, 4, 5, 1, 6] = out874) = true) := by decide +kernel

theorem checked870 : fastSearch 4 10 [2, 0, 5, 3, 4, 7, 1, 6] = out870 :=
  of_decide_eq_true checkedBatch870.1

theorem next871 : fastNext 4 [2, 0, 3, 5, 4, 1, 7, 6] = [[[2], [0, 3, 5], [4], [1], [7], [6]], [[2], [0, 3], [5], [4], [1, 7], [6]], [[2], [0], [3, 5], [4], [1, 7], [6]]] :=
  of_decide_eq_true checkedBatch870.2.1

theorem checked872 : fastSearch 4 10 [3, 2, 1, 0, 4, 7, 5, 6] = out872 :=
  of_decide_eq_true checkedBatch870.2.2.1

theorem checked873 : fastSearch 4 9 [3, 2, 7, 0, 4, 1, 5, 6] = out873 :=
  of_decide_eq_true checkedBatch870.2.2.2.1

theorem checked874 : fastSearch 4 9 [3, 2, 0, 7, 4, 5, 1, 6] = out874 :=
  of_decide_eq_true checkedBatch870.2.2.2.2

def out875 : List Schedule := []

def out876 : List Schedule := []

def out877 : List Schedule := []

def out878 : List Schedule := []

def out879 : List Schedule := []

private theorem checkedBatch875 :
    (decide (fastSearch 4 9 [2, 3, 7, 0, 4, 5, 1, 6] = out875) = true) ∧
    (decide (fastSearch 4 9 [3, 2, 0, 7, 4, 1, 6, 5] = out876) = true) ∧
    (decide (fastSearch 4 9 [2, 3, 7, 0, 4, 1, 6, 5] = out877) = true) ∧
    (decide (fastSearch 4 9 [2, 3, 0, 7, 4, 6, 5, 1] = out878) = true) ∧
    (decide (fastSearch 4 9 [3, 2, 7, 0, 4, 6, 5, 1] = out879) = true) := by decide +kernel

theorem checked875 : fastSearch 4 9 [2, 3, 7, 0, 4, 5, 1, 6] = out875 :=
  of_decide_eq_true checkedBatch875.1

theorem checked876 : fastSearch 4 9 [3, 2, 0, 7, 4, 1, 6, 5] = out876 :=
  of_decide_eq_true checkedBatch875.2.1

theorem checked877 : fastSearch 4 9 [2, 3, 7, 0, 4, 1, 6, 5] = out877 :=
  of_decide_eq_true checkedBatch875.2.2.1

theorem checked878 : fastSearch 4 9 [2, 3, 0, 7, 4, 6, 5, 1] = out878 :=
  of_decide_eq_true checkedBatch875.2.2.2.1

theorem checked879 : fastSearch 4 9 [3, 2, 7, 0, 4, 6, 5, 1] = out879 :=
  of_decide_eq_true checkedBatch875.2.2.2.2

end MarkedDeterminantCoverage4
