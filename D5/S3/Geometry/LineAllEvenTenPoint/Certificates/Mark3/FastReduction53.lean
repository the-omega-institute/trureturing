/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction53
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction53.next1060
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next1060 : fastNext 3 [1, 5, 3, 0, 2, 7, 4, 6] = [[[1, 5], [3], [0, 2], [7], [4], [6]], [[1, 5], [3], [0], [2, 7], [4], [6]], [[1], [5], [3], [0, 2, 7], [4], [6]], [[1, 5], [3], [0], [2], [7], [4, 6]], [[1], [5], [3], [0, 2], [7], [4, 6]], [[1], [5], [3], [0], [2, 7], [4, 6]], [[1, 5], [3], [0, 2, 7], [4, 6]]] := by decide +kernel

def out1061 : List Schedule := []

theorem checked1061 : fastSearch 3 11 [1, 0, 3, 5, 7, 2, 6, 4] = out1061 := by decide +kernel

def out1062 : List Schedule := []

theorem checked1062 : fastSearch 3 11 [1, 5, 3, 0, 7, 2, 6, 4] = out1062 := by decide +kernel

theorem next1063 : fastNext 3 [1, 0, 3, 5, 2, 7, 4, 6] = [[[1], [0, 3, 5], [2], [7], [4], [6]], [[1], [0], [3], [5], [2, 7], [4, 6]], [[1], [0, 3, 5], [2, 7], [4, 6]]] := by decide +kernel

theorem next1064 : fastNext 3 [1, 0, 3, 2, 5, 4, 7, 6] = [[[1], [0], [3], [2, 5], [4, 7], [6]]] := by decide +kernel

def out1065 : List Schedule := []

theorem checked1065 : fastSearch 3 11 [0, 3, 5, 2, 7, 1, 4, 6] = out1065 := by decide +kernel

def out1066 : List Schedule := []

theorem checked1066 : fastSearch 3 11 [0, 3, 5, 2, 1, 7, 6, 4] = out1066 := by decide +kernel

def out1067 : List Schedule := []

theorem checked1067 : fastSearch 3 11 [0, 3, 2, 5, 7, 1, 6, 4] = out1067 := by decide +kernel

def out1068 : List Schedule := []

theorem checked1068 : fastSearch 3 11 [3, 0, 5, 2, 7, 1, 6, 4] = out1068 := by decide +kernel

theorem next1069 : fastNext 3 [0, 3, 2, 5, 1, 7, 4, 6] = [[[0], [3], [2, 5], [1, 7], [4], [6]], [[0], [3], [2, 5], [1], [7], [4, 6]], [[0], [3], [2], [5], [1, 7], [4, 6]], [[0, 3], [2, 5], [1, 7], [4, 6]]] := by decide +kernel

theorem next1070 : fastNext 3 [0, 3, 2, 1, 5, 4, 7, 6] = [[[0], [3], [2], [1, 5], [4, 7], [6]]] := by decide +kernel

def out1071 : List Schedule := []

theorem checked1071 : fastSearch 3 13 [3, 2, 1, 0, 5, 4, 7, 6] = out1071 := by decide +kernel

def out1072 : List Schedule := []

theorem checked1072 : fastSearch 3 12 [1, 5, 2, 0, 4, 3, 7, 6] = out1072 := by decide +kernel

def out1073 : List Schedule := []

theorem checked1073 : fastSearch 3 11 [5, 1, 2, 4, 0, 7, 3, 6] = out1073 := by decide +kernel

def out1074 : List Schedule := []

theorem checked1074 : fastSearch 3 11 [5, 1, 2, 0, 7, 4, 3, 6] = out1074 := by decide +kernel

def out1075 : List Schedule := []

theorem checked1075 : fastSearch 3 11 [1, 5, 2, 7, 4, 0, 3, 6] = out1075 := by decide +kernel

def out1076 : List Schedule := []

theorem checked1076 : fastSearch 3 11 [1, 5, 2, 7, 4, 0, 6, 3] = out1076 := by decide +kernel

theorem next1077 : fastNext 3 [1, 5, 2, 0, 4, 7, 3, 6] = [[[1, 5], [2], [0, 4], [7], [3], [6]], [[1, 5], [2], [0], [4, 7], [3], [6]], [[1], [5], [2], [0, 4, 7], [3], [6]], [[1], [5], [2], [0, 4, 7], [3, 6]]] := by decide +kernel

theorem next1078 : fastNext 3 [1, 0, 2, 5, 4, 3, 7, 6] = [[[1], [0, 2, 5], [4], [3], [7], [6]], [[1], [0, 2, 5], [4], [3, 7], [6]]] := by decide +kernel

def out1079 : List Schedule := []

theorem checked1079 : fastSearch 3 13 [0, 2, 1, 5, 4, 3, 7, 6] = out1079 := by decide +kernel

end MarkedDeterminantCoverage3
