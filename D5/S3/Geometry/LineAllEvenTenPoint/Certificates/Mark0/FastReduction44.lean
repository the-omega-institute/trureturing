/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction44
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction44.next880
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next880 : fastNext 0 [0, 3, 4, 1, 2, 6, 7, 5] = [[[0], [3, 4], [1, 2], [6], [7], [5]], [[0], [3, 4], [1], [2, 6], [7], [5]], [[0], [3], [4], [1, 2, 6], [7], [5]], [[0, 3], [4], [1, 2, 6], [7], [5]], [[0, 3, 4], [1, 2, 6], [7], [5]], [[0], [3, 4], [1], [2], [6, 7], [5]], [[0], [3], [4], [1, 2], [6, 7], [5]], [[0, 3, 4], [1, 2], [6, 7], [5]], [[0], [3], [4], [1], [2, 6, 7], [5]], [[0, 3], [4], [1], [2, 6, 7], [5]], [[0, 3, 4], [1], [2, 6, 7], [5]], [[0, 3], [4], [1, 2, 6, 7], [5]], [[0, 3, 4], [1, 2, 6, 7], [5]]] := by decide +kernel

def out881 : List Schedule := []

theorem checked881 : fastSearch 0 10 [0, 3, 6, 4, 1, 2, 7, 5] = out881 := by decide +kernel

def out882 : List Schedule := []

theorem checked882 : fastSearch 0 10 [3, 0, 6, 4, 1, 2, 7, 5] = out882 := by decide +kernel

def out883 : List Schedule := []

theorem checked883 : fastSearch 0 9 [0, 4, 3, 1, 7, 6, 2, 5] = out883 := by decide +kernel

def out884 : List Schedule := []

theorem checked884 : fastSearch 0 9 [0, 3, 4, 7, 6, 1, 2, 5] = out884 := by decide +kernel

def out885 : List Schedule := []

theorem checked885 : fastSearch 0 9 [3, 0, 4, 7, 6, 1, 2, 5] = out885 := by decide +kernel

def out886 : List Schedule := []

theorem checked886 : fastSearch 0 9 [4, 3, 0, 7, 6, 1, 2, 5] = out886 := by decide +kernel

def out887 : List Schedule := []

theorem checked887 : fastSearch 0 9 [0, 4, 3, 1, 6, 7, 5, 2] = out887 := by decide +kernel

def out888 : List Schedule := []

theorem checked888 : fastSearch 0 9 [0, 3, 4, 6, 1, 7, 5, 2] = out888 := by decide +kernel

def out889 : List Schedule := []

theorem checked889 : fastSearch 0 9 [4, 3, 0, 6, 1, 7, 5, 2] = out889 := by decide +kernel

def out890 : List Schedule := []

theorem checked890 : fastSearch 0 9 [0, 3, 4, 1, 7, 6, 5, 2] = out890 := by decide +kernel

def out891 : List Schedule := []

theorem checked891 : fastSearch 0 9 [4, 3, 0, 1, 7, 6, 5, 2] = out891 := by decide +kernel

def out892 : List Schedule := []

theorem checked892 : fastSearch 0 9 [0, 4, 3, 7, 6, 1, 5, 2] = out892 := by decide +kernel

def out893 : List Schedule := []

theorem checked893 : fastSearch 0 9 [4, 3, 0, 7, 6, 1, 5, 2] = out893 := by decide +kernel

theorem next894 : fastNext 0 [0, 3, 4, 1, 6, 7, 2, 5] = [[[0], [3, 4], [1, 6], [7], [2], [5]], [[0], [3, 4], [1], [6, 7], [2], [5]], [[0], [3], [4], [1, 6, 7], [2], [5]], [[0, 3], [4], [1, 6, 7], [2], [5]], [[0, 3, 4], [1, 6, 7], [2], [5]], [[0], [3, 4], [1], [6], [7], [2, 5]], [[0], [3], [4], [1, 6], [7], [2, 5]], [[0, 3, 4], [1, 6], [7], [2, 5]], [[0], [3], [4], [1], [6, 7], [2, 5]], [[0, 3, 4], [1], [6, 7], [2, 5]], [[0], [3, 4], [1, 6, 7], [2, 5]], [[0, 3, 4], [1, 6, 7], [2, 5]]] := by decide +kernel

def out895 : List Schedule := []

theorem checked895 : fastSearch 0 10 [0, 3, 1, 6, 4, 7, 2, 5] = out895 := by decide +kernel

theorem next896 : fastNext 0 [0, 3, 1, 4, 6, 2, 7, 5] = [[[0], [3], [1, 4, 6], [2], [7], [5]], [[0, 3], [1, 4, 6], [2], [7], [5]], [[0], [3], [1, 4], [6], [2, 7], [5]], [[0], [3], [1], [4, 6], [2, 7], [5]]] := by decide +kernel

def out897 : List Schedule := []

theorem checked897 : fastSearch 0 11 [3, 0, 4, 1, 6, 2, 7, 5] = out897 := by decide +kernel

theorem next898 : fastNext 0 [0, 3, 1, 4, 2, 6, 5, 7] = [[[0], [3], [1, 4], [2, 6], [5], [7]], [[0], [3], [1, 4], [2], [6], [5, 7]], [[0], [3], [1], [4], [2, 6], [5, 7]], [[0, 3], [1, 4], [2, 6], [5, 7]]] := by decide +kernel

def out899 : List Schedule := []

theorem checked899 : fastSearch 0 11 [0, 3, 6, 2, 1, 4, 5, 7] = out899 := by decide +kernel

end MarkedDeterminantCoverage0
