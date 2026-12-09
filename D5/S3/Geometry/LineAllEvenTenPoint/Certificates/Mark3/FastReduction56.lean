/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction56
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction56.checked1120
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1120 : List Schedule := []

theorem checked1120 : fastSearch 3 13 [2, 1, 0, 4, 3, 7, 6, 5] = out1120 := by decide +kernel

def out1121 : List Schedule := [[[[1], [0, 4], [3], [7], [2, 6], [5]], [[1], [4], [0, 3, 7], [6], [2], [5]], [[1], [4], [7], [3], [0, 6], [2, 5]], [[1, 4, 7], [3, 6], [0], [5], [2]], [[7], [4], [1, 6], [3], [0, 5], [2]], [[7], [4], [6], [1, 3, 5], [0], [2]], [[7], [4, 6], [5], [3], [1], [0, 2]], [[7], [6], [4, 5], [3], [1, 2], [0]]], [[[1], [0, 4], [3], [7], [2, 6], [5]], [[1], [4], [0, 3, 7], [6], [2], [5]], [[1], [4], [7], [3], [0, 6], [2, 5]], [[1, 4, 7], [3, 6], [0], [5], [2]], [[7], [4], [1, 6], [3], [0, 5], [2]], [[7], [4, 6], [1], [3], [5], [0, 2]], [[7], [6], [4], [1, 3, 5], [2], [0]], [[7], [6], [4, 5], [3], [1, 2], [0]]], [[[1], [0, 4], [3], [7], [2, 6], [5]], [[1], [4], [0, 3, 7], [6], [2], [5]], [[1], [4], [7], [3], [0, 6], [2, 5]], [[1, 4, 7], [3, 6], [0], [5], [2]], [[7], [4], [1, 6], [3], [0, 5], [2]], [[7], [4, 6], [1, 3, 5], [0, 2]], [[7], [6], [4, 5], [3], [1, 2], [0]]]]

theorem checked1121 : fastSearch 3 12 [1, 0, 4, 3, 7, 2, 6, 5] = out1121 := by decide +kernel

def out1122 : List Schedule := [[[[0, 4], [7], [3], [1], [2, 6], [5]], [[4], [0, 7], [3], [1, 6], [2], [5]], [[4], [7], [0], [3, 6], [1, 2, 5]], [[4, 7], [0, 6], [3], [5], [2], [1]], [[7], [4], [6], [0, 3, 5], [2], [1]], [[7], [4, 6], [5], [3], [0, 2], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

theorem checked1122 : fastSearch 3 11 [0, 4, 7, 3, 1, 2, 6, 5] = out1122 := by decide +kernel

def out1123 : List Schedule := [[[[4], [0], [1, 3, 7], [6], [2], [5]], [[4], [0, 7], [3], [1, 6], [2], [5]], [[4], [7], [0], [3, 6], [1, 2, 5]], [[4, 7], [0, 6], [3], [5], [2], [1]], [[7], [4], [6], [0, 3, 5], [2], [1]], [[7], [4, 6], [5], [3], [0, 2], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

theorem checked1123 : fastSearch 3 11 [4, 0, 1, 3, 7, 6, 2, 5] = out1123 := by decide +kernel

def out1124 : List Schedule := [[[[4], [0, 7], [3], [1, 6], [2], [5]], [[4], [7], [0], [3, 6], [1, 2, 5]], [[4, 7], [0, 6], [3], [5], [2], [1]], [[7], [4], [6], [0, 3, 5], [2], [1]], [[7], [4, 6], [5], [3], [0, 2], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

theorem checked1124 : fastSearch 3 11 [4, 0, 7, 3, 1, 6, 2, 5] = out1124 := by decide +kernel

theorem next1125 : fastNext 3 [0, 4, 1, 3, 7, 2, 6, 5] = [[[0], [4], [1, 3, 7], [2], [6], [5]], [[0, 4], [1], [3], [7], [2, 6], [5]], [[0, 4], [1, 3, 7], [2, 6], [5]]] := by decide +kernel

theorem next1126 : fastNext 3 [0, 1, 4, 3, 2, 7, 6, 5] = [[[0, 1, 4], [3], [2], [7], [6], [5]], [[0, 1], [4], [3], [2, 7], [6], [5]], [[0], [1, 4], [3], [2, 7], [6], [5]]] := by decide +kernel

def out1127 : List Schedule := [[[[1], [0, 4], [3], [2, 7], [6], [5]], [[1], [4], [0, 3, 7], [2], [6], [5]], [[1], [4, 7], [3], [0], [2, 6], [5]], [[1, 7], [4], [3], [0, 6], [2], [5]], [[7], [1], [4], [3, 6], [0, 2, 5]], [[7], [1, 4, 6], [3], [5], [2], [0]], [[7], [6], [4], [1, 3, 5], [2], [0]], [[7], [6], [4, 5], [3], [1, 2], [0]]], [[[1], [0, 4], [3], [2, 7], [6], [5]], [[1], [4], [0, 3, 7], [2], [6], [5]], [[1], [4], [7], [3], [0, 2, 6], [5]], [[1, 4, 7], [3, 6], [2], [0], [5]], [[7], [4], [1, 6], [3], [2], [0, 5]], [[7], [4, 6], [1], [3], [2, 5], [0]], [[7], [6], [4], [1, 3, 5], [2], [0]], [[7], [6], [4, 5], [3], [1, 2], [0]]]]

theorem checked1127 : fastSearch 3 13 [1, 0, 4, 3, 2, 7, 6, 5] = out1127 := by decide +kernel

def out1128 : List Schedule := []

theorem checked1128 : fastSearch 3 13 [0, 4, 3, 2, 1, 7, 6, 5] = out1128 := by decide +kernel

def out1129 : List Schedule := []

theorem checked1129 : fastSearch 3 13 [4, 3, 2, 1, 0, 7, 6, 5] = out1129 := by decide +kernel

def out1130 : List Schedule := []

theorem checked1130 : fastSearch 3 13 [2, 1, 0, 3, 7, 6, 5, 4] = out1130 := by decide +kernel

def out1131 : List Schedule := []

theorem checked1131 : fastSearch 3 13 [0, 1, 3, 2, 7, 6, 5, 4] = out1131 := by decide +kernel

def out1132 : List Schedule := []

theorem checked1132 : fastSearch 3 13 [1, 0, 3, 2, 7, 6, 5, 4] = out1132 := by decide +kernel

def out1133 : List Schedule := []

theorem checked1133 : fastSearch 3 13 [0, 3, 2, 1, 7, 6, 5, 4] = out1133 := by decide +kernel

def out1134 : List Schedule := []

theorem checked1134 : fastSearch 3 13 [3, 2, 1, 0, 7, 6, 5, 4] = out1134 := by decide +kernel

def out1135 : List Schedule := []

theorem checked1135 : fastSearch 3 13 [0, 1, 2, 7, 6, 5, 4, 3] = out1135 := by decide +kernel

def out1136 : List Schedule := []

theorem checked1136 : fastSearch 3 13 [1, 0, 2, 7, 6, 5, 4, 3] = out1136 := by decide +kernel

def out1137 : List Schedule := []

theorem checked1137 : fastSearch 3 13 [0, 2, 1, 7, 6, 5, 4, 3] = out1137 := by decide +kernel

def out1138 : List Schedule := []

theorem checked1138 : fastSearch 3 13 [2, 1, 0, 7, 6, 5, 4, 3] = out1138 := by decide +kernel

def out1139 : List Schedule := []

theorem checked1139 : fastSearch 3 13 [0, 1, 7, 6, 5, 4, 3, 2] = out1139 := by decide +kernel

end MarkedDeterminantCoverage3
