/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction44
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction44.checked880
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out880 : List Schedule := []

theorem checked880 : fastSearch 3 10 [7, 2, 0, 3, 5, 1, 6, 4] = out880 := by decide +kernel

theorem next881 : fastNext 3 [0, 2, 7, 3, 1, 5, 4, 6] = [[[0, 2, 7], [3], [1], [5], [4], [6]], [[0, 2], [7], [3], [1, 5], [4], [6]], [[0], [2, 7], [3], [1, 5], [4], [6]], [[0, 2], [7], [3], [1], [5], [4, 6]], [[0], [2, 7], [3], [1], [5], [4, 6]], [[0], [2], [7], [3], [1, 5], [4, 6]], [[0, 2, 7], [3], [1, 5], [4, 6]]] := by decide +kernel

def out882 : List Schedule := [[[[2], [0, 7], [3], [1, 5], [6], [4]], [[2, 7], [0], [3], [5], [1, 6], [4]], [[7], [2], [0, 3, 5, 6], [1, 4]], [[7], [2, 6], [5], [3], [0, 4], [1]], [[7], [6], [2, 5], [3], [4], [0, 1]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

theorem checked882 : fastSearch 3 11 [2, 0, 7, 3, 1, 5, 6, 4] = out882 := by decide +kernel

theorem next883 : fastNext 3 [0, 2, 1, 3, 7, 5, 4, 6] = [[[0], [2], [1, 3, 7], [5], [4], [6]], [[0, 2], [1], [3], [7], [5], [4, 6]], [[0, 2], [1, 3, 7], [5], [4, 6]]] := by decide +kernel

def out884 : List Schedule := []

theorem checked884 : fastSearch 3 10 [2, 7, 3, 0, 1, 5, 4, 6] = out884 := by decide +kernel

def out885 : List Schedule := []

theorem checked885 : fastSearch 3 10 [2, 0, 3, 7, 5, 1, 6, 4] = out885 := by decide +kernel

def out886 : List Schedule := []

theorem checked886 : fastSearch 3 10 [2, 7, 3, 0, 5, 1, 6, 4] = out886 := by decide +kernel

theorem next887 : fastNext 3 [2, 0, 3, 7, 1, 5, 4, 6] = [[[2], [0, 3, 7], [1], [5], [4], [6]], [[2], [0], [3], [7], [1, 5], [4, 6]], [[2], [0, 3, 7], [1, 5], [4, 6]]] := by decide +kernel

def out888 : List Schedule := [[[[0], [2], [3, 7], [1, 5, 6], [4]], [[0, 2, 7], [3, 6], [5], [1], [4]], [[7], [2], [0, 6], [3], [5], [1, 4]], [[7], [2], [6], [0, 3, 5], [4], [1]], [[7], [2, 6], [5], [3], [0, 4], [1]], [[7], [6], [2, 5], [3], [4], [0, 1]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

theorem checked888 : fastSearch 3 11 [0, 2, 3, 7, 1, 5, 6, 4] = out888 := by decide +kernel

def out889 : List Schedule := []

theorem checked889 : fastSearch 3 11 [3, 2, 0, 7, 1, 5, 6, 4] = out889 := by decide +kernel

theorem next890 : fastNext 3 [0, 2, 3, 1, 7, 5, 4, 6] = [[[0, 2], [3], [1, 7], [5], [4], [6]], [[0, 2], [3], [1], [7], [5], [4, 6]], [[0], [2], [3], [1, 7], [5], [4, 6]], [[0, 2, 3], [1, 7], [5], [4, 6]]] := by decide +kernel

def out891 : List Schedule := []

theorem checked891 : fastSearch 3 12 [2, 0, 1, 7, 5, 4, 3, 6] = out891 := by decide +kernel

def out892 : List Schedule := []

theorem checked892 : fastSearch 3 12 [0, 2, 7, 5, 4, 3, 1, 6] = out892 := by decide +kernel

def out893 : List Schedule := []

theorem checked893 : fastSearch 3 12 [2, 0, 7, 5, 4, 3, 1, 6] = out893 := by decide +kernel

theorem next894 : fastNext 3 [0, 2, 1, 3, 4, 5, 7, 6] = [[[0], [2], [1, 3, 4], [5], [7], [6]], [[0, 2], [1], [3], [4, 5], [7], [6]], [[0, 2], [1, 3, 4, 5], [7], [6]], [[0, 2], [1], [3], [4], [5, 7], [6]], [[0, 2], [1, 3, 4], [5, 7], [6]], [[0], [2], [1], [3], [4, 5, 7], [6]], [[0], [2], [1, 3], [4, 5, 7], [6]], [[0, 2], [1], [3, 4, 5, 7], [6]], [[0], [2], [1, 3, 4, 5, 7], [6]], [[0, 2], [1, 3, 4, 5, 7], [6]]] := by decide +kernel

def out895 : List Schedule := []

theorem checked895 : fastSearch 3 12 [3, 2, 1, 5, 4, 0, 7, 6] = out895 := by decide +kernel

def out896 : List Schedule := []

theorem checked896 : fastSearch 3 11 [3, 2, 4, 1, 7, 0, 5, 6] = out896 := by decide +kernel

def out897 : List Schedule := []

theorem checked897 : fastSearch 3 11 [3, 2, 4, 1, 0, 7, 6, 5] = out897 := by decide +kernel

def out898 : List Schedule := []

theorem checked898 : fastSearch 3 11 [3, 2, 1, 4, 7, 0, 6, 5] = out898 := by decide +kernel

theorem next899 : fastNext 3 [3, 2, 1, 4, 0, 7, 5, 6] = [[[3], [2], [1, 4], [0, 7], [5], [6]], [[3], [2], [1, 4], [0], [7], [5, 6]], [[3], [2], [1], [4], [0, 7], [5, 6]]] := by decide +kernel

end MarkedDeterminantCoverage3
