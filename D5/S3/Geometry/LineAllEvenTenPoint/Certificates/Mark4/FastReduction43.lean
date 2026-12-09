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

def out860 : List Schedule := []

theorem checked860 : fastSearch 4 12 [1, 2, 0, 7, 5, 4, 3, 6] = out860 := by decide +kernel

def out861 : List Schedule := []

theorem checked861 : fastSearch 4 12 [1, 0, 7, 5, 4, 3, 2, 6] = out861 := by decide +kernel

def out862 : List Schedule := []

theorem checked862 : fastSearch 4 12 [1, 7, 5, 4, 3, 2, 0, 6] = out862 := by decide +kernel

theorem next863 : fastNext 4 [1, 0, 2, 3, 4, 5, 7, 6] = [[[1], [0, 2, 3], [4], [5], [7], [6]], [[1], [0, 2, 3], [4, 5], [7], [6]], [[1], [0], [2], [3, 4, 5], [7], [6]], [[1], [0, 2, 3, 4, 5], [7], [6]], [[1], [0, 2], [3], [4], [5, 7], [6]], [[1], [0], [2, 3], [4], [5, 7], [6]], [[1], [0, 2, 3, 4], [5, 7], [6]], [[1], [0, 2, 3], [4, 5, 7], [6]], [[1], [0, 2], [3, 4, 5, 7], [6]], [[1], [0], [2, 3, 4, 5, 7], [6]], [[1], [0, 2, 3, 4, 5, 7], [6]]] := by decide +kernel

def out864 : List Schedule := [[[[2, 5], [3], [0], [4], [1, 7], [6]], [[5], [2], [3], [0, 4, 7], [1], [6]], [[5], [2], [3, 7], [4], [0], [1, 6]], [[5], [2, 7], [3], [4], [0, 6], [1]], [[5, 7], [2, 3, 4, 6], [0], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]]]

theorem checked864 : fastSearch 4 10 [2, 5, 3, 0, 4, 1, 7, 6] = out864 := by decide +kernel

def out865 : List Schedule := []

theorem checked865 : fastSearch 4 9 [3, 2, 5, 0, 4, 7, 1, 6] = out865 := by decide +kernel

def out866 : List Schedule := []

theorem checked866 : fastSearch 4 9 [3, 2, 0, 5, 4, 7, 6, 1] = out866 := by decide +kernel

def out867 : List Schedule := []

theorem checked867 : fastSearch 4 9 [2, 3, 5, 0, 4, 7, 6, 1] = out867 := by decide +kernel

def out868 : List Schedule := []

theorem checked868 : fastSearch 4 9 [3, 2, 5, 0, 7, 4, 6, 1] = out868 := by decide +kernel

theorem next869 : fastNext 4 [2, 3, 0, 5, 4, 7, 1, 6] = [[[2, 3], [0, 5], [4], [7], [1], [6]], [[2, 3], [0], [5], [4], [7], [1, 6]], [[2], [3], [0, 5], [4], [7], [1, 6]], [[2, 3], [0, 5], [4, 7], [1, 6]]] := by decide +kernel

def out870 : List Schedule := []

theorem checked870 : fastSearch 4 10 [2, 0, 5, 3, 4, 7, 1, 6] = out870 := by decide +kernel

theorem next871 : fastNext 4 [2, 0, 3, 5, 4, 1, 7, 6] = [[[2], [0, 3, 5], [4], [1], [7], [6]], [[2], [0, 3], [5], [4], [1, 7], [6]], [[2], [0], [3, 5], [4], [1, 7], [6]]] := by decide +kernel

def out872 : List Schedule := []

theorem checked872 : fastSearch 4 10 [3, 2, 1, 0, 4, 7, 5, 6] = out872 := by decide +kernel

def out873 : List Schedule := []

theorem checked873 : fastSearch 4 9 [3, 2, 7, 0, 4, 1, 5, 6] = out873 := by decide +kernel

def out874 : List Schedule := []

theorem checked874 : fastSearch 4 9 [3, 2, 0, 7, 4, 5, 1, 6] = out874 := by decide +kernel

def out875 : List Schedule := []

theorem checked875 : fastSearch 4 9 [2, 3, 7, 0, 4, 5, 1, 6] = out875 := by decide +kernel

def out876 : List Schedule := []

theorem checked876 : fastSearch 4 9 [3, 2, 0, 7, 4, 1, 6, 5] = out876 := by decide +kernel

def out877 : List Schedule := []

theorem checked877 : fastSearch 4 9 [2, 3, 7, 0, 4, 1, 6, 5] = out877 := by decide +kernel

def out878 : List Schedule := []

theorem checked878 : fastSearch 4 9 [2, 3, 0, 7, 4, 6, 5, 1] = out878 := by decide +kernel

def out879 : List Schedule := []

theorem checked879 : fastSearch 4 9 [3, 2, 7, 0, 4, 6, 5, 1] = out879 := by decide +kernel

end MarkedDeterminantCoverage4
