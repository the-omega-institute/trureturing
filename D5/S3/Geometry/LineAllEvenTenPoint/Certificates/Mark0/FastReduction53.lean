/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction53
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction53.checked1060
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1060 : List Schedule := []

theorem checked1060 : fastSearch 0 9 [0, 4, 6, 3, 2, 1, 7, 5] = out1060 := by decide +kernel

def out1061 : List Schedule := []

theorem checked1061 : fastSearch 0 9 [4, 0, 6, 3, 2, 1, 7, 5] = out1061 := by decide +kernel

def out1062 : List Schedule := []

theorem checked1062 : fastSearch 0 9 [6, 4, 0, 3, 2, 1, 7, 5] = out1062 := by decide +kernel

def out1063 : List Schedule := []

theorem checked1063 : fastSearch 0 9 [0, 6, 4, 1, 2, 7, 3, 5] = out1063 := by decide +kernel

def out1064 : List Schedule := []

theorem checked1064 : fastSearch 0 9 [0, 4, 6, 2, 1, 7, 3, 5] = out1064 := by decide +kernel

def out1065 : List Schedule := []

theorem checked1065 : fastSearch 0 9 [6, 4, 0, 2, 1, 7, 3, 5] = out1065 := by decide +kernel

def out1066 : List Schedule := []

theorem checked1066 : fastSearch 0 9 [0, 4, 6, 1, 7, 3, 2, 5] = out1066 := by decide +kernel

def out1067 : List Schedule := []

theorem checked1067 : fastSearch 0 9 [4, 0, 6, 1, 7, 3, 2, 5] = out1067 := by decide +kernel

def out1068 : List Schedule := []

theorem checked1068 : fastSearch 0 9 [6, 4, 0, 1, 7, 3, 2, 5] = out1068 := by decide +kernel

def out1069 : List Schedule := []

theorem checked1069 : fastSearch 0 9 [4, 0, 6, 7, 3, 2, 1, 5] = out1069 := by decide +kernel

def out1070 : List Schedule := []

theorem checked1070 : fastSearch 0 9 [6, 4, 0, 7, 3, 2, 1, 5] = out1070 := by decide +kernel

theorem next1071 : fastNext 0 [0, 4, 6, 1, 2, 3, 7, 5] = [[[0], [4, 6], [1, 2], [3], [7], [5]], [[0], [4, 6], [1], [2, 3], [7], [5]], [[0], [4], [6], [1, 2, 3], [7], [5]], [[0, 4], [6], [1, 2, 3], [7], [5]], [[0, 4, 6], [1, 2, 3], [7], [5]], [[0], [4, 6], [1], [2], [3, 7], [5]], [[0], [4], [6], [1, 2], [3, 7], [5]], [[0, 4, 6], [1, 2], [3, 7], [5]], [[0], [4], [6], [1], [2, 3, 7], [5]], [[0, 4], [6], [1], [2, 3, 7], [5]], [[0, 4, 6], [1], [2, 3, 7], [5]], [[0, 4], [6], [1, 2, 3, 7], [5]], [[0, 4, 6], [1, 2, 3, 7], [5]]] := by decide +kernel

def out1072 : List Schedule := []

theorem checked1072 : fastSearch 0 10 [4, 0, 6, 1, 3, 2, 7, 5] = out1072 := by decide +kernel

def out1073 : List Schedule := []

theorem checked1073 : fastSearch 0 10 [0, 4, 1, 6, 2, 7, 5, 3] = out1073 := by decide +kernel

def out1074 : List Schedule := []

theorem checked1074 : fastSearch 0 10 [4, 0, 1, 6, 2, 7, 5, 3] = out1074 := by decide +kernel

def out1075 : List Schedule := []

theorem checked1075 : fastSearch 0 10 [4, 0, 1, 6, 7, 5, 3, 2] = out1075 := by decide +kernel

def out1076 : List Schedule := []

theorem checked1076 : fastSearch 0 10 [4, 0, 6, 1, 7, 5, 3, 2] = out1076 := by decide +kernel

theorem next1077 : fastNext 0 [0, 4, 1, 6, 2, 3, 5, 7] = [[[0], [4], [1, 6], [2, 3], [5], [7]], [[0], [4], [1, 6], [2], [3, 5], [7]], [[0], [4], [1], [6], [2, 3, 5], [7]], [[0, 4], [1], [6], [2, 3, 5], [7]], [[0], [4], [1, 6], [2], [3], [5, 7]], [[0], [4], [1], [6], [2, 3], [5, 7]], [[0, 4], [1, 6], [2, 3], [5, 7]], [[0], [4], [1], [6], [2], [3, 5, 7]], [[0, 4], [1], [6], [2], [3, 5, 7]], [[0, 4], [1], [6], [2, 3, 5, 7]], [[0, 4], [1, 6], [2, 3, 5, 7]]] := by decide +kernel

def out1078 : List Schedule := []

theorem checked1078 : fastSearch 0 10 [0, 4, 6, 2, 1, 5, 3, 7] = out1078 := by decide +kernel

def out1079 : List Schedule := []

theorem checked1079 : fastSearch 0 10 [4, 0, 6, 2, 1, 5, 3, 7] = out1079 := by decide +kernel

end MarkedDeterminantCoverage0
