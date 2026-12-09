/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction56
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction56.checked1120
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1120 : List Schedule := []

theorem checked1120 : fastSearch 0 10 [0, 1, 4, 6, 7, 3, 2, 5] = out1120 := by decide +kernel

def out1121 : List Schedule := []

theorem checked1121 : fastSearch 0 10 [1, 0, 4, 6, 7, 3, 2, 5] = out1121 := by decide +kernel

def out1122 : List Schedule := []

theorem checked1122 : fastSearch 0 10 [4, 1, 0, 6, 7, 3, 2, 5] = out1122 := by decide +kernel

def out1123 : List Schedule := []

theorem checked1123 : fastSearch 0 10 [0, 6, 4, 1, 7, 3, 2, 5] = out1123 := by decide +kernel

def out1124 : List Schedule := []

theorem checked1124 : fastSearch 0 10 [6, 4, 1, 0, 7, 3, 2, 5] = out1124 := by decide +kernel

theorem next1125 : fastNext 0 [0, 1, 4, 6, 2, 3, 7, 5] = [[[0], [1, 4, 6], [2], [3], [7], [5]], [[0], [1, 4], [6], [2, 3], [7], [5]], [[0], [1], [4, 6], [2, 3], [7], [5]], [[0, 1, 4, 6], [2, 3], [7], [5]], [[0], [1, 4], [6], [2], [3, 7], [5]], [[0], [1], [4, 6], [2], [3, 7], [5]], [[0, 1, 4, 6], [2], [3, 7], [5]], [[0], [1], [4], [6], [2, 3, 7], [5]], [[0, 1], [4], [6], [2, 3, 7], [5]], [[0, 1, 4], [6], [2, 3, 7], [5]], [[0], [1, 4, 6], [2, 3, 7], [5]], [[0, 1, 4, 6], [2, 3, 7], [5]]] := by decide +kernel

def out1126 : List Schedule := []

theorem checked1126 : fastSearch 0 11 [4, 1, 0, 6, 2, 3, 7, 5] = out1126 := by decide +kernel

def out1127 : List Schedule := []

theorem checked1127 : fastSearch 0 11 [0, 1, 4, 2, 6, 7, 5, 3] = out1127 := by decide +kernel

def out1128 : List Schedule := []

theorem checked1128 : fastSearch 0 11 [1, 0, 4, 2, 6, 7, 5, 3] = out1128 := by decide +kernel

def out1129 : List Schedule := []

theorem checked1129 : fastSearch 0 11 [4, 1, 0, 2, 6, 7, 5, 3] = out1129 := by decide +kernel

def out1130 : List Schedule := []

theorem checked1130 : fastSearch 0 11 [0, 4, 1, 6, 2, 7, 5, 3] = out1130 := by decide +kernel

def out1131 : List Schedule := []

theorem checked1131 : fastSearch 0 11 [4, 1, 0, 6, 2, 7, 5, 3] = out1131 := by decide +kernel

theorem next1132 : fastNext 0 [0, 1, 4, 2, 6, 3, 5, 7] = [[[0], [1, 4], [2, 6], [3], [5], [7]], [[0], [1, 4], [2], [6], [3, 5], [7]], [[0], [1], [4], [2, 6], [3, 5], [7]], [[0, 1, 4], [2, 6], [3, 5], [7]], [[0], [1, 4], [2], [6], [3], [5, 7]], [[0], [1], [4], [2, 6], [3], [5, 7]], [[0, 1, 4], [2, 6], [3], [5, 7]], [[0], [1], [4], [2], [6], [3, 5, 7]], [[0, 1], [4], [2], [6], [3, 5, 7]], [[0, 1, 4], [2], [6], [3, 5, 7]], [[0], [1, 4], [2, 6], [3, 5, 7]], [[0, 1, 4], [2, 6], [3, 5, 7]]] := by decide +kernel

def out1133 : List Schedule := []

theorem checked1133 : fastSearch 0 12 [4, 2, 1, 0, 6, 3, 5, 7] = out1133 := by decide +kernel

def out1134 : List Schedule := []

theorem checked1134 : fastSearch 0 11 [0, 4, 1, 3, 2, 6, 7, 5] = out1134 := by decide +kernel

def out1135 : List Schedule := []

theorem checked1135 : fastSearch 0 11 [0, 1, 4, 6, 3, 2, 7, 5] = out1135 := by decide +kernel

def out1136 : List Schedule := []

theorem checked1136 : fastSearch 0 11 [1, 0, 4, 6, 3, 2, 7, 5] = out1136 := by decide +kernel

def out1137 : List Schedule := []

theorem checked1137 : fastSearch 0 11 [4, 1, 0, 6, 3, 2, 7, 5] = out1137 := by decide +kernel

def out1138 : List Schedule := []

theorem checked1138 : fastSearch 0 11 [0, 4, 1, 2, 3, 7, 6, 5] = out1138 := by decide +kernel

def out1139 : List Schedule := []

theorem checked1139 : fastSearch 0 11 [4, 1, 0, 3, 2, 7, 6, 5] = out1139 := by decide +kernel

end MarkedDeterminantCoverage0
