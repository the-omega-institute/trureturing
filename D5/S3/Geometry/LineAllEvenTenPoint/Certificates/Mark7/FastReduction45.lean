/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction45
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction45.checked900
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out900 : List Schedule := []

theorem checked900 : fastSearch 7 10 [3, 2, 0, 1, 6, 5, 4, 7] = out900 := by decide +kernel

def out901 : List Schedule := []

theorem checked901 : fastSearch 7 10 [2, 3, 1, 0, 6, 5, 4, 7] = out901 := by decide +kernel

def out902 : List Schedule := []

theorem checked902 : fastSearch 7 10 [2, 3, 0, 6, 5, 1, 4, 7] = out902 := by decide +kernel

def out903 : List Schedule := []

theorem checked903 : fastSearch 7 10 [2, 3, 5, 1, 0, 6, 7, 4] = out903 := by decide +kernel

def out904 : List Schedule := []

theorem checked904 : fastSearch 7 10 [2, 3, 0, 6, 5, 1, 7, 4] = out904 := by decide +kernel

def out905 : List Schedule := []

theorem checked905 : fastSearch 7 10 [2, 3, 6, 5, 1, 0, 7, 4] = out905 := by decide +kernel

def out906 : List Schedule := []

theorem checked906 : fastSearch 7 10 [3, 2, 6, 5, 1, 0, 7, 4] = out906 := by decide +kernel

theorem next907 : fastNext 7 [2, 3, 0, 1, 5, 6, 4, 7] = [[[2, 3], [0, 1], [5], [6], [4], [7]], [[2, 3], [0], [1, 5], [6], [4], [7]], [[2], [3], [0, 1, 5], [6], [4], [7]], [[2, 3], [0], [1], [5, 6], [4], [7]], [[2], [3], [0, 1], [5, 6], [4], [7]], [[2], [3], [0], [1, 5, 6], [4], [7]], [[2], [3], [0, 1, 5], [6], [4, 7]], [[2, 3], [0, 1], [5, 6], [4, 7]], [[2], [3], [0], [1, 5, 6], [4, 7]], [[2], [3], [0, 1, 5, 6], [4, 7]], [[2, 3], [0, 1, 5, 6], [4, 7]]] := by decide +kernel

def out908 : List Schedule := []

theorem checked908 : fastSearch 7 10 [2, 5, 3, 0, 1, 6, 4, 7] = out908 := by decide +kernel

def out909 : List Schedule := []

theorem checked909 : fastSearch 7 9 [3, 2, 0, 6, 5, 1, 4, 7] = out909 := by decide +kernel

def out910 : List Schedule := []

theorem checked910 : fastSearch 7 9 [2, 3, 6, 5, 0, 1, 4, 7] = out910 := by decide +kernel

def out911 : List Schedule := []

theorem checked911 : fastSearch 7 9 [3, 2, 0, 5, 6, 4, 1, 7] = out911 := by decide +kernel

def out912 : List Schedule := []

theorem checked912 : fastSearch 7 9 [2, 3, 5, 0, 6, 4, 1, 7] = out912 := by decide +kernel

def out913 : List Schedule := []

theorem checked913 : fastSearch 7 9 [2, 3, 0, 6, 5, 4, 1, 7] = out913 := by decide +kernel

def out914 : List Schedule := []

theorem checked914 : fastSearch 7 9 [3, 2, 6, 5, 0, 4, 1, 7] = out914 := by decide +kernel

def out915 : List Schedule := []

theorem checked915 : fastSearch 7 9 [2, 3, 6, 5, 0, 1, 7, 4] = out915 := by decide +kernel

def out916 : List Schedule := []

theorem checked916 : fastSearch 7 9 [3, 2, 5, 0, 6, 7, 4, 1] = out916 := by decide +kernel

def out917 : List Schedule := []

theorem checked917 : fastSearch 7 9 [3, 2, 0, 6, 5, 7, 4, 1] = out917 := by decide +kernel

def out918 : List Schedule := []

theorem checked918 : fastSearch 7 9 [2, 3, 6, 5, 0, 7, 4, 1] = out918 := by decide +kernel

def out919 : List Schedule := []

theorem checked919 : fastSearch 7 9 [3, 2, 6, 5, 0, 7, 4, 1] = out919 := by decide +kernel

end MarkedDeterminantCoverage7
