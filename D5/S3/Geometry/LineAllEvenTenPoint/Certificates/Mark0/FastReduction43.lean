/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction43
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction43.checked860
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out860 : List Schedule := []

theorem checked860 : fastSearch 0 9 [0, 6, 4, 3, 7, 2, 1, 5] = out860 := by decide +kernel

def out861 : List Schedule := []

theorem checked861 : fastSearch 0 9 [6, 4, 3, 0, 7, 2, 1, 5] = out861 := by decide +kernel

theorem next862 : fastNext 0 [0, 3, 4, 6, 1, 2, 7, 5] = [[[0], [3, 4, 6], [1], [2], [7], [5]], [[0], [3, 4], [6], [1, 2], [7], [5]], [[0], [3], [4, 6], [1, 2], [7], [5]], [[0, 3, 4, 6], [1, 2], [7], [5]], [[0], [3, 4], [6], [1], [2, 7], [5]], [[0], [3], [4, 6], [1], [2, 7], [5]], [[0, 3, 4, 6], [1], [2, 7], [5]], [[0], [3], [4], [6], [1, 2, 7], [5]], [[0, 3], [4], [6], [1, 2, 7], [5]], [[0, 3, 4], [6], [1, 2, 7], [5]], [[0], [3, 4, 6], [1, 2, 7], [5]], [[0, 3, 4, 6], [1, 2, 7], [5]]] := by decide +kernel

def out863 : List Schedule := []

theorem checked863 : fastSearch 0 10 [4, 3, 0, 6, 1, 2, 7, 5] = out863 := by decide +kernel

def out864 : List Schedule := []

theorem checked864 : fastSearch 0 10 [0, 3, 4, 1, 6, 7, 5, 2] = out864 := by decide +kernel

def out865 : List Schedule := []

theorem checked865 : fastSearch 0 10 [3, 0, 4, 1, 6, 7, 5, 2] = out865 := by decide +kernel

def out866 : List Schedule := []

theorem checked866 : fastSearch 0 10 [4, 3, 0, 1, 6, 7, 5, 2] = out866 := by decide +kernel

def out867 : List Schedule := []

theorem checked867 : fastSearch 0 10 [0, 4, 3, 6, 1, 7, 5, 2] = out867 := by decide +kernel

def out868 : List Schedule := []

theorem checked868 : fastSearch 0 10 [4, 3, 0, 6, 1, 7, 5, 2] = out868 := by decide +kernel

theorem next869 : fastNext 0 [0, 3, 4, 1, 6, 2, 5, 7] = [[[0], [3, 4], [1, 6], [2], [5], [7]], [[0], [3, 4], [1], [6], [2, 5], [7]], [[0], [3], [4], [1, 6], [2, 5], [7]], [[0, 3, 4], [1, 6], [2, 5], [7]], [[0], [3, 4], [1], [6], [2], [5, 7]], [[0], [3], [4], [1, 6], [2], [5, 7]], [[0, 3, 4], [1, 6], [2], [5, 7]], [[0], [3], [4], [1], [6], [2, 5, 7]], [[0, 3], [4], [1], [6], [2, 5, 7]], [[0, 3, 4], [1], [6], [2, 5, 7]], [[0], [3, 4], [1, 6], [2, 5, 7]], [[0, 3, 4], [1, 6], [2, 5, 7]]] := by decide +kernel

def out870 : List Schedule := []

theorem checked870 : fastSearch 0 10 [0, 4, 3, 2, 1, 6, 7, 5] = out870 := by decide +kernel

def out871 : List Schedule := []

theorem checked871 : fastSearch 0 10 [3, 0, 4, 6, 2, 1, 7, 5] = out871 := by decide +kernel

def out872 : List Schedule := []

theorem checked872 : fastSearch 0 10 [0, 4, 3, 1, 2, 7, 6, 5] = out872 := by decide +kernel

def out873 : List Schedule := []

theorem checked873 : fastSearch 0 10 [0, 3, 4, 2, 1, 7, 6, 5] = out873 := by decide +kernel

def out874 : List Schedule := []

theorem checked874 : fastSearch 0 10 [4, 3, 0, 2, 1, 7, 6, 5] = out874 := by decide +kernel

def out875 : List Schedule := []

theorem checked875 : fastSearch 0 10 [0, 3, 4, 1, 7, 6, 2, 5] = out875 := by decide +kernel

def out876 : List Schedule := []

theorem checked876 : fastSearch 0 10 [3, 0, 4, 1, 7, 6, 2, 5] = out876 := by decide +kernel

def out877 : List Schedule := []

theorem checked877 : fastSearch 0 10 [4, 3, 0, 1, 7, 6, 2, 5] = out877 := by decide +kernel

def out878 : List Schedule := []

theorem checked878 : fastSearch 0 10 [3, 0, 4, 7, 6, 2, 1, 5] = out878 := by decide +kernel

def out879 : List Schedule := []

theorem checked879 : fastSearch 0 10 [4, 3, 0, 7, 6, 2, 1, 5] = out879 := by decide +kernel

end MarkedDeterminantCoverage0
