/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction43
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction43.checked860
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def out860 : List Schedule := []

def out861 : List Schedule := []

def out862 : List Schedule := []

def out864 : List Schedule := []

private theorem checkedBatch860 :
    (decide (fastSearch 7 12 [1, 2, 0, 5, 3, 7, 6, 4] = out860) = true) ∧
    (decide (fastSearch 7 12 [1, 0, 5, 3, 2, 7, 6, 4] = out861) = true) ∧
    (decide (fastSearch 7 12 [1, 5, 3, 2, 0, 7, 6, 4] = out862) = true) ∧
    (decide (fastNext 7 [1, 0, 2, 3, 5, 4, 6, 7] = [[[1], [0, 2, 3], [5], [4], [6], [7]],
      [[1], [0, 2], [3, 5], [4], [6], [7]],
      [[1], [0], [2, 3, 5], [4], [6], [7]],
      [[1], [0, 2], [3], [5], [4, 6], [7]],
      [[1], [0], [2, 3], [5], [4, 6], [7]],
      [[1], [0], [2], [3, 5], [4, 6], [7]],
      [[1], [0, 2, 3], [5], [4], [6, 7]],
      [[1], [0], [2, 3, 5], [4], [6, 7]],
      [[1], [0, 2, 3, 5], [4], [6, 7]],
      [[1], [0, 2, 3], [5], [4, 6, 7]],
      [[1], [0, 2], [3, 5], [4, 6, 7]],
      [[1], [0], [2, 3, 5], [4, 6, 7]],
      [[1], [0, 2, 3, 5], [4, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [3, 2, 5, 0, 1, 4, 6, 7] = out864) = true) := by decide +kernel

theorem checked860 : fastSearch 7 12 [1, 2, 0, 5, 3, 7, 6, 4] = out860 :=
  of_decide_eq_true checkedBatch860.1

theorem checked861 : fastSearch 7 12 [1, 0, 5, 3, 2, 7, 6, 4] = out861 :=
  of_decide_eq_true checkedBatch860.2.1

theorem checked862 : fastSearch 7 12 [1, 5, 3, 2, 0, 7, 6, 4] = out862 :=
  of_decide_eq_true checkedBatch860.2.2.1

theorem next863 : fastNext 7 [1, 0, 2, 3, 5, 4, 6, 7] = [[[1], [0, 2, 3], [5], [4], [6], [7]], [[1], [0, 2], [3, 5], [4], [6], [7]], [[1], [0], [2, 3, 5], [4], [6], [7]], [[1], [0, 2], [3], [5], [4, 6], [7]], [[1], [0], [2, 3], [5], [4, 6], [7]], [[1], [0], [2], [3, 5], [4, 6], [7]], [[1], [0, 2, 3], [5], [4], [6, 7]], [[1], [0], [2, 3, 5], [4], [6, 7]], [[1], [0, 2, 3, 5], [4], [6, 7]], [[1], [0, 2, 3], [5], [4, 6, 7]], [[1], [0, 2], [3, 5], [4, 6, 7]], [[1], [0], [2, 3, 5], [4, 6, 7]], [[1], [0, 2, 3, 5], [4, 6, 7]]] :=
  of_decide_eq_true checkedBatch860.2.2.2.1

theorem checked864 : fastSearch 7 10 [3, 2, 5, 0, 1, 4, 6, 7] = out864 :=
  of_decide_eq_true checkedBatch860.2.2.2.2

def out865 : List Schedule := []

def out866 : List Schedule := []

def out867 : List Schedule := []

def out868 : List Schedule := []

def out869 : List Schedule := []

private theorem checkedBatch865 :
    (decide (fastSearch 7 10 [3, 2, 0, 5, 4, 1, 6, 7] = out865) = true) ∧
    (decide (fastSearch 7 9 [5, 3, 2, 0, 4, 1, 6, 7] = out866) = true) ∧
    (decide (fastSearch 7 9 [3, 2, 5, 4, 0, 1, 6, 7] = out867) = true) ∧
    (decide (fastSearch 7 9 [2, 5, 3, 4, 0, 1, 6, 7] = out868) = true) ∧
    (decide (fastSearch 7 9 [3, 2, 5, 0, 4, 6, 1, 7] = out869) = true) := by decide +kernel

theorem checked865 : fastSearch 7 10 [3, 2, 0, 5, 4, 1, 6, 7] = out865 :=
  of_decide_eq_true checkedBatch865.1

theorem checked866 : fastSearch 7 9 [5, 3, 2, 0, 4, 1, 6, 7] = out866 :=
  of_decide_eq_true checkedBatch865.2.1

theorem checked867 : fastSearch 7 9 [3, 2, 5, 4, 0, 1, 6, 7] = out867 :=
  of_decide_eq_true checkedBatch865.2.2.1

theorem checked868 : fastSearch 7 9 [2, 5, 3, 4, 0, 1, 6, 7] = out868 :=
  of_decide_eq_true checkedBatch865.2.2.2.1

theorem checked869 : fastSearch 7 9 [3, 2, 5, 0, 4, 6, 1, 7] = out869 :=
  of_decide_eq_true checkedBatch865.2.2.2.2

def out870 : List Schedule := []

def out871 : List Schedule := []

def out872 : List Schedule := []

def out873 : List Schedule := []

def out874 : List Schedule := []

private theorem checkedBatch870 :
    (decide (fastSearch 7 9 [2, 5, 3, 0, 4, 6, 1, 7] = out870) = true) ∧
    (decide (fastSearch 7 9 [2, 3, 5, 4, 0, 6, 1, 7] = out871) = true) ∧
    (decide (fastSearch 7 9 [5, 3, 2, 4, 0, 6, 1, 7] = out872) = true) ∧
    (decide (fastSearch 7 9 [5, 3, 2, 0, 4, 1, 7, 6] = out873) = true) ∧
    (decide (fastSearch 7 9 [5, 3, 2, 0, 4, 7, 6, 1] = out874) = true) := by decide +kernel

theorem checked870 : fastSearch 7 9 [2, 5, 3, 0, 4, 6, 1, 7] = out870 :=
  of_decide_eq_true checkedBatch870.1

theorem checked871 : fastSearch 7 9 [2, 3, 5, 4, 0, 6, 1, 7] = out871 :=
  of_decide_eq_true checkedBatch870.2.1

theorem checked872 : fastSearch 7 9 [5, 3, 2, 4, 0, 6, 1, 7] = out872 :=
  of_decide_eq_true checkedBatch870.2.2.1

theorem checked873 : fastSearch 7 9 [5, 3, 2, 0, 4, 1, 7, 6] = out873 :=
  of_decide_eq_true checkedBatch870.2.2.2.1

theorem checked874 : fastSearch 7 9 [5, 3, 2, 0, 4, 7, 6, 1] = out874 :=
  of_decide_eq_true checkedBatch870.2.2.2.2

def out875 : List Schedule := []

def out876 : List Schedule := []

def out877 : List Schedule := []

def out879 : List Schedule := []

private theorem checkedBatch875 :
    (decide (fastSearch 7 9 [3, 2, 5, 4, 0, 7, 6, 1] = out875) = true) ∧
    (decide (fastSearch 7 9 [2, 5, 3, 4, 0, 7, 6, 1] = out876) = true) ∧
    (decide (fastSearch 7 9 [5, 3, 2, 4, 0, 7, 6, 1] = out877) = true) ∧
    (decide (fastNext 7 [2, 3, 5, 0, 4, 1, 6, 7] = [[[2, 3, 5], [0], [4], [1], [6], [7]],
      [[2, 3], [5], [0, 4], [1], [6], [7]],
      [[2], [3, 5], [0, 4], [1], [6], [7]],
      [[2, 3], [5], [0], [4], [1, 6], [7]],
      [[2], [3, 5], [0], [4], [1, 6], [7]],
      [[2], [3], [5], [0, 4], [1, 6], [7]],
      [[2, 3, 5], [0, 4], [1, 6], [7]],
      [[2, 3, 5], [0], [4], [1], [6, 7]],
      [[2, 3, 5], [0], [4], [1, 6, 7]],
      [[2, 3], [5], [0, 4], [1, 6, 7]],
      [[2], [3, 5], [0, 4], [1, 6, 7]],
      [[2, 3, 5], [0, 4], [1, 6, 7]]]) = true) ∧
    (decide (fastSearch 7 10 [3, 2, 0, 5, 1, 6, 4, 7] = out879) = true) := by decide +kernel

theorem checked875 : fastSearch 7 9 [3, 2, 5, 4, 0, 7, 6, 1] = out875 :=
  of_decide_eq_true checkedBatch875.1

theorem checked876 : fastSearch 7 9 [2, 5, 3, 4, 0, 7, 6, 1] = out876 :=
  of_decide_eq_true checkedBatch875.2.1

theorem checked877 : fastSearch 7 9 [5, 3, 2, 4, 0, 7, 6, 1] = out877 :=
  of_decide_eq_true checkedBatch875.2.2.1

theorem next878 : fastNext 7 [2, 3, 5, 0, 4, 1, 6, 7] = [[[2, 3, 5], [0], [4], [1], [6], [7]], [[2, 3], [5], [0, 4], [1], [6], [7]], [[2], [3, 5], [0, 4], [1], [6], [7]], [[2, 3], [5], [0], [4], [1, 6], [7]], [[2], [3, 5], [0], [4], [1, 6], [7]], [[2], [3], [5], [0, 4], [1, 6], [7]], [[2, 3, 5], [0, 4], [1, 6], [7]], [[2, 3, 5], [0], [4], [1], [6, 7]], [[2, 3, 5], [0], [4], [1, 6, 7]], [[2, 3], [5], [0, 4], [1, 6, 7]], [[2], [3, 5], [0, 4], [1, 6, 7]], [[2, 3, 5], [0, 4], [1, 6, 7]]] :=
  of_decide_eq_true checkedBatch875.2.2.2.1

theorem checked879 : fastSearch 7 10 [3, 2, 0, 5, 1, 6, 4, 7] = out879 :=
  of_decide_eq_true checkedBatch875.2.2.2.2

end MarkedDeterminantCoverage7
