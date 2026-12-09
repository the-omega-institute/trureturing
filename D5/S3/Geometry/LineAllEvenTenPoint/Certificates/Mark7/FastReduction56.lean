/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction56
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction56.checked1120
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1120 : List Schedule := []

theorem checked1120 : fastSearch 7 8 [3, 5, 6, 0, 7, 4, 2, 1] = out1120 := by decide +kernel

def out1121 : List Schedule := []

theorem checked1121 : fastSearch 7 8 [5, 3, 6, 0, 7, 4, 2, 1] = out1121 := by decide +kernel

theorem next1122 : fastNext 7 [3, 5, 0, 6, 1, 2, 4, 7] = [[[3, 5], [0, 6], [1], [2], [4], [7]], [[3, 5], [0], [6], [1, 2], [4], [7]], [[3], [5], [0, 6], [1, 2], [4], [7]], [[3, 5], [0], [6], [1], [2, 4], [7]], [[3], [5], [0, 6], [1], [2, 4], [7]], [[3], [5], [0], [6], [1, 2, 4], [7]], [[3, 5], [0, 6], [1, 2, 4], [7]], [[3, 5], [0, 6], [1, 2], [4, 7]], [[3, 5], [0, 6], [1], [2, 4, 7]], [[3, 5], [0], [6], [1, 2, 4, 7]], [[3], [5], [0, 6], [1, 2, 4, 7]], [[3, 5], [0, 6], [1, 2, 4, 7]]] := by decide +kernel

def out1123 : List Schedule := []

theorem checked1123 : fastSearch 7 9 [3, 5, 0, 1, 6, 4, 2, 7] = out1123 := by decide +kernel

def out1124 : List Schedule := []

theorem checked1124 : fastSearch 7 9 [3, 0, 5, 6, 1, 4, 2, 7] = out1124 := by decide +kernel

def out1125 : List Schedule := []

theorem checked1125 : fastSearch 7 9 [3, 5, 0, 6, 1, 7, 4, 2] = out1125 := by decide +kernel

theorem next1126 : fastNext 7 [3, 0, 5, 1, 6, 2, 4, 7] = [[[3], [0, 5], [1, 6], [2], [4], [7]], [[3], [0, 5], [1], [6], [2, 4], [7]], [[3], [0], [5], [1, 6], [2, 4], [7]], [[3], [0, 5], [1, 6], [2, 4, 7]]] := by decide +kernel

def out1127 : List Schedule := []

theorem checked1127 : fastSearch 7 10 [3, 5, 1, 0, 2, 6, 7, 4] = out1127 := by decide +kernel

theorem next1128 : fastNext 7 [3, 0, 1, 5, 2, 6, 4, 7] = [[[3], [0, 1, 5], [2], [6], [4], [7]], [[3], [0, 1], [5], [2, 6], [4], [7]], [[3], [0], [1, 5], [2, 6], [4], [7]], [[3], [0, 1, 5], [2], [6], [4, 7]]] := by decide +kernel

def out1129 : List Schedule := []

theorem checked1129 : fastSearch 7 10 [5, 3, 0, 1, 2, 6, 4, 7] = out1129 := by decide +kernel

def out1130 : List Schedule := []

theorem checked1130 : fastSearch 7 10 [0, 5, 3, 2, 1, 6, 4, 7] = out1130 := by decide +kernel

def out1131 : List Schedule := []

theorem checked1131 : fastSearch 7 10 [0, 5, 3, 1, 6, 2, 4, 7] = out1131 := by decide +kernel

def out1132 : List Schedule := []

theorem checked1132 : fastSearch 7 10 [0, 3, 5, 6, 2, 1, 4, 7] = out1132 := by decide +kernel

def out1133 : List Schedule := []

theorem checked1133 : fastSearch 7 10 [5, 3, 0, 6, 2, 1, 4, 7] = out1133 := by decide +kernel

def out1134 : List Schedule := []

theorem checked1134 : fastSearch 7 10 [5, 3, 0, 1, 2, 6, 7, 4] = out1134 := by decide +kernel

def out1135 : List Schedule := []

theorem checked1135 : fastSearch 7 10 [0, 3, 5, 6, 2, 1, 7, 4] = out1135 := by decide +kernel

def out1136 : List Schedule := []

theorem checked1136 : fastSearch 7 10 [5, 3, 0, 6, 2, 1, 7, 4] = out1136 := by decide +kernel

theorem next1137 : fastNext 7 [0, 3, 5, 1, 2, 6, 4, 7] = [[[0, 3, 5], [1], [2], [6], [4], [7]], [[0, 3], [5], [1, 2], [6], [4], [7]], [[0], [3, 5], [1, 2], [6], [4], [7]], [[0, 3], [5], [1], [2, 6], [4], [7]], [[0], [3, 5], [1], [2, 6], [4], [7]], [[0], [3], [5], [1, 2, 6], [4], [7]], [[0, 3, 5], [1, 2, 6], [4], [7]], [[0, 3, 5], [1], [2], [6], [4, 7]], [[0], [3], [5], [1, 2, 6], [4, 7]], [[0, 3, 5], [1, 2, 6], [4, 7]]] := by decide +kernel

def out1138 : List Schedule := []

theorem checked1138 : fastSearch 7 11 [0, 3, 1, 5, 6, 4, 2, 7] = out1138 := by decide +kernel

def out1139 : List Schedule := []

theorem checked1139 : fastSearch 7 11 [3, 0, 5, 1, 6, 4, 2, 7] = out1139 := by decide +kernel

end MarkedDeterminantCoverage7
