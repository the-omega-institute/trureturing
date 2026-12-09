/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction44
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction44.checked880
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out880 : List Schedule := []

theorem checked880 : fastSearch 7 9 [5, 3, 2, 0, 1, 6, 4, 7] = out880 := by decide +kernel

def out881 : List Schedule := []

theorem checked881 : fastSearch 7 9 [3, 2, 5, 1, 0, 6, 4, 7] = out881 := by decide +kernel

def out882 : List Schedule := []

theorem checked882 : fastSearch 7 9 [2, 5, 3, 1, 0, 6, 4, 7] = out882 := by decide +kernel

def out883 : List Schedule := []

theorem checked883 : fastSearch 7 9 [3, 2, 5, 0, 6, 1, 4, 7] = out883 := by decide +kernel

def out884 : List Schedule := []

theorem checked884 : fastSearch 7 9 [2, 5, 3, 0, 6, 1, 4, 7] = out884 := by decide +kernel

def out885 : List Schedule := []

theorem checked885 : fastSearch 7 9 [2, 3, 5, 6, 1, 0, 4, 7] = out885 := by decide +kernel

def out886 : List Schedule := []

theorem checked886 : fastSearch 7 9 [5, 3, 2, 6, 1, 0, 4, 7] = out886 := by decide +kernel

def out887 : List Schedule := []

theorem checked887 : fastSearch 7 9 [5, 3, 2, 0, 1, 6, 7, 4] = out887 := by decide +kernel

def out888 : List Schedule := []

theorem checked888 : fastSearch 7 9 [2, 3, 5, 6, 1, 0, 7, 4] = out888 := by decide +kernel

def out889 : List Schedule := []

theorem checked889 : fastSearch 7 9 [5, 3, 2, 6, 1, 0, 7, 4] = out889 := by decide +kernel

theorem next890 : fastNext 7 [2, 3, 5, 0, 1, 6, 4, 7] = [[[2, 3, 5], [0], [1], [6], [4], [7]], [[2, 3], [5], [0, 1], [6], [4], [7]], [[2], [3, 5], [0, 1], [6], [4], [7]], [[2, 3], [5], [0], [1, 6], [4], [7]], [[2], [3, 5], [0], [1, 6], [4], [7]], [[2], [3], [5], [0, 1, 6], [4], [7]], [[2, 3, 5], [0, 1, 6], [4], [7]], [[2, 3, 5], [0], [1], [6], [4, 7]], [[2], [3], [5], [0, 1, 6], [4, 7]], [[2, 3, 5], [0, 1, 6], [4, 7]]] := by decide +kernel

def out891 : List Schedule := []

theorem checked891 : fastSearch 7 10 [2, 3, 0, 5, 6, 4, 1, 7] = out891 := by decide +kernel

def out892 : List Schedule := []

theorem checked892 : fastSearch 7 10 [3, 2, 5, 0, 6, 4, 1, 7] = out892 := by decide +kernel

def out893 : List Schedule := []

theorem checked893 : fastSearch 7 10 [3, 2, 5, 0, 4, 1, 7, 6] = out893 := by decide +kernel

def out894 : List Schedule := []

theorem checked894 : fastSearch 7 10 [3, 2, 5, 0, 1, 7, 6, 4] = out894 := by decide +kernel

def out895 : List Schedule := []

theorem checked895 : fastSearch 7 10 [3, 2, 0, 5, 7, 6, 4, 1] = out895 := by decide +kernel

def out896 : List Schedule := []

theorem checked896 : fastSearch 7 10 [2, 3, 5, 0, 7, 6, 4, 1] = out896 := by decide +kernel

def out897 : List Schedule := []

theorem checked897 : fastSearch 7 10 [3, 2, 5, 0, 7, 6, 4, 1] = out897 := by decide +kernel

theorem next898 : fastNext 7 [2, 3, 0, 5, 1, 4, 6, 7] = [[[2, 3], [0, 5], [1], [4], [6], [7]], [[2, 3], [0], [5], [1, 4], [6], [7]], [[2], [3], [0, 5], [1, 4], [6], [7]], [[2, 3], [0], [5], [1], [4, 6], [7]], [[2], [3], [0, 5], [1], [4, 6], [7]], [[2], [3], [0], [5], [1, 4, 6], [7]], [[2, 3], [0, 5], [1, 4, 6], [7]], [[2, 3], [0, 5], [1, 4], [6, 7]], [[2, 3], [0, 5], [1], [4, 6, 7]], [[2, 3], [0], [5], [1, 4, 6, 7]], [[2], [3], [0, 5], [1, 4, 6, 7]], [[2, 3], [0, 5], [1, 4, 6, 7]]] := by decide +kernel

def out899 : List Schedule := []

theorem checked899 : fastSearch 7 10 [3, 2, 1, 0, 5, 6, 4, 7] = out899 := by decide +kernel

end MarkedDeterminantCoverage7
