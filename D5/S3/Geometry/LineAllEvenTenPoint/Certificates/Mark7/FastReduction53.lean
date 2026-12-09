/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction53
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction53.checked1060
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1060 : List Schedule := []

theorem checked1060 : fastSearch 7 11 [1, 0, 5, 3, 4, 2, 6, 7] = out1060 := by decide +kernel

def out1061 : List Schedule := []

theorem checked1061 : fastSearch 7 9 [5, 1, 3, 0, 6, 2, 4, 7] = out1061 := by decide +kernel

def out1062 : List Schedule := []

theorem checked1062 : fastSearch 7 9 [1, 5, 6, 3, 0, 2, 4, 7] = out1062 := by decide +kernel

def out1063 : List Schedule := []

theorem checked1063 : fastSearch 7 9 [5, 1, 0, 3, 6, 4, 2, 7] = out1063 := by decide +kernel

def out1064 : List Schedule := []

theorem checked1064 : fastSearch 7 9 [1, 5, 0, 6, 3, 4, 2, 7] = out1064 := by decide +kernel

def out1065 : List Schedule := []

theorem checked1065 : fastSearch 7 9 [5, 1, 6, 3, 0, 4, 2, 7] = out1065 := by decide +kernel

def out1066 : List Schedule := []

theorem checked1066 : fastSearch 7 9 [1, 5, 6, 3, 0, 2, 7, 4] = out1066 := by decide +kernel

def out1067 : List Schedule := []

theorem checked1067 : fastSearch 7 9 [5, 1, 3, 0, 6, 7, 4, 2] = out1067 := by decide +kernel

def out1068 : List Schedule := []

theorem checked1068 : fastSearch 7 9 [5, 1, 0, 6, 3, 7, 4, 2] = out1068 := by decide +kernel

def out1069 : List Schedule := []

theorem checked1069 : fastSearch 7 9 [1, 5, 6, 3, 0, 7, 4, 2] = out1069 := by decide +kernel

def out1070 : List Schedule := []

theorem checked1070 : fastSearch 7 9 [5, 1, 6, 3, 0, 7, 4, 2] = out1070 := by decide +kernel

theorem next1071 : fastNext 7 [1, 5, 0, 3, 6, 2, 4, 7] = [[[1, 5], [0, 3], [6], [2], [4], [7]], [[1, 5], [0], [3, 6], [2], [4], [7]], [[1], [5], [0, 3, 6], [2], [4], [7]], [[1, 5], [0], [3], [6], [2, 4], [7]], [[1], [5], [0, 3], [6], [2, 4], [7]], [[1], [5], [0], [3, 6], [2, 4], [7]], [[1, 5], [0, 3, 6], [2, 4], [7]], [[1], [5], [0, 3, 6], [2], [4, 7]], [[1, 5], [0, 3], [6], [2, 4, 7]], [[1, 5], [0], [3, 6], [2, 4, 7]], [[1], [5], [0, 3, 6], [2, 4, 7]], [[1, 5], [0, 3, 6], [2, 4, 7]]] := by decide +kernel

theorem next1072 : fastNext 7 [1, 0, 5, 3, 2, 6, 4, 7] = [[[1], [0, 5], [3], [2, 6], [4], [7]]] := by decide +kernel

def out1073 : List Schedule := []

theorem checked1073 : fastSearch 7 11 [1, 0, 3, 5, 6, 4, 2, 7] = out1073 := by decide +kernel

def out1074 : List Schedule := []

theorem checked1074 : fastSearch 7 11 [1, 5, 3, 0, 6, 4, 2, 7] = out1074 := by decide +kernel

def out1075 : List Schedule := []

theorem checked1075 : fastSearch 7 11 [1, 5, 3, 0, 2, 4, 7, 6] = out1075 := by decide +kernel

def out1076 : List Schedule := []

theorem checked1076 : fastSearch 7 11 [1, 5, 3, 0, 2, 7, 6, 4] = out1076 := by decide +kernel

def out1077 : List Schedule := []

theorem checked1077 : fastSearch 7 11 [1, 3, 0, 5, 7, 6, 4, 2] = out1077 := by decide +kernel

def out1078 : List Schedule := []

theorem checked1078 : fastSearch 7 11 [1, 0, 5, 3, 7, 6, 4, 2] = out1078 := by decide +kernel

def out1079 : List Schedule := []

theorem checked1079 : fastSearch 7 11 [1, 5, 3, 0, 7, 6, 4, 2] = out1079 := by decide +kernel

end MarkedDeterminantCoverage7
