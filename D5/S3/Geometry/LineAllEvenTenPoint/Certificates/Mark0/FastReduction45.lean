/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction45
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction45.checked900
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out900 : List Schedule := []

theorem checked900 : fastSearch 0 11 [3, 0, 6, 2, 1, 4, 5, 7] = out900 := by decide +kernel

def out901 : List Schedule := []

theorem checked901 : fastSearch 0 10 [0, 3, 6, 1, 5, 2, 4, 7] = out901 := by decide +kernel

def out902 : List Schedule := []

theorem checked902 : fastSearch 0 10 [0, 3, 6, 1, 2, 5, 7, 4] = out902 := by decide +kernel

def out903 : List Schedule := []

theorem checked903 : fastSearch 0 10 [3, 0, 6, 1, 5, 2, 7, 4] = out903 := by decide +kernel

theorem next904 : fastNext 0 [0, 3, 1, 6, 2, 5, 4, 7] = [[[0], [3], [1, 6], [2, 5], [4], [7]], [[0], [3], [1, 6], [2], [5], [4, 7]], [[0], [3], [1], [6], [2, 5], [4, 7]], [[0, 3], [1, 6], [2, 5], [4, 7]]] := by decide +kernel

def out905 : List Schedule := []

theorem checked905 : fastSearch 0 10 [0, 3, 6, 1, 4, 2, 7, 5] = out905 := by decide +kernel

def out906 : List Schedule := []

theorem checked906 : fastSearch 0 9 [0, 6, 3, 2, 1, 7, 4, 5] = out906 := by decide +kernel

def out907 : List Schedule := []

theorem checked907 : fastSearch 0 9 [0, 6, 3, 1, 7, 2, 4, 5] = out907 := by decide +kernel

def out908 : List Schedule := []

theorem checked908 : fastSearch 0 9 [0, 3, 6, 7, 2, 1, 4, 5] = out908 := by decide +kernel

def out909 : List Schedule := []

theorem checked909 : fastSearch 0 9 [3, 0, 6, 7, 2, 1, 4, 5] = out909 := by decide +kernel

def out910 : List Schedule := []

theorem checked910 : fastSearch 0 9 [6, 3, 0, 7, 2, 1, 4, 5] = out910 := by decide +kernel

def out911 : List Schedule := []

theorem checked911 : fastSearch 0 9 [0, 6, 3, 1, 2, 7, 5, 4] = out911 := by decide +kernel

def out912 : List Schedule := []

theorem checked912 : fastSearch 0 9 [0, 3, 6, 2, 1, 7, 5, 4] = out912 := by decide +kernel

def out913 : List Schedule := []

theorem checked913 : fastSearch 0 9 [6, 3, 0, 2, 1, 7, 5, 4] = out913 := by decide +kernel

def out914 : List Schedule := []

theorem checked914 : fastSearch 0 9 [0, 3, 6, 1, 7, 2, 5, 4] = out914 := by decide +kernel

def out915 : List Schedule := []

theorem checked915 : fastSearch 0 9 [6, 3, 0, 1, 7, 2, 5, 4] = out915 := by decide +kernel

def out916 : List Schedule := []

theorem checked916 : fastSearch 0 9 [0, 6, 3, 7, 2, 1, 5, 4] = out916 := by decide +kernel

def out917 : List Schedule := []

theorem checked917 : fastSearch 0 9 [6, 3, 0, 7, 2, 1, 5, 4] = out917 := by decide +kernel

theorem next918 : fastNext 0 [0, 3, 6, 1, 2, 7, 4, 5] = [[[0], [3, 6], [1, 2], [7], [4], [5]], [[0], [3, 6], [1], [2, 7], [4], [5]], [[0], [3], [6], [1, 2, 7], [4], [5]], [[0, 3], [6], [1, 2, 7], [4], [5]], [[0, 3, 6], [1, 2, 7], [4], [5]], [[0], [3, 6], [1], [2], [7], [4, 5]], [[0], [3], [6], [1, 2], [7], [4, 5]], [[0, 3, 6], [1, 2], [7], [4, 5]], [[0], [3], [6], [1], [2, 7], [4, 5]], [[0, 3, 6], [1], [2, 7], [4, 5]], [[0], [3, 6], [1, 2, 7], [4, 5]], [[0, 3, 6], [1, 2, 7], [4, 5]]] := by decide +kernel

def out919 : List Schedule := []

theorem checked919 : fastSearch 0 10 [0, 3, 1, 6, 7, 4, 2, 5] = out919 := by decide +kernel

end MarkedDeterminantCoverage0
