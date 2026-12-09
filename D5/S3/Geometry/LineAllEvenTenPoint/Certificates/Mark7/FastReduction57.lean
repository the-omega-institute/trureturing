/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction57
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction57.checked1140
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1140 : List Schedule := []

theorem checked1140 : fastSearch 7 11 [3, 0, 5, 1, 4, 2, 7, 6] = out1140 := by decide +kernel

def out1141 : List Schedule := []

theorem checked1141 : fastSearch 7 11 [3, 0, 5, 1, 2, 7, 6, 4] = out1141 := by decide +kernel

def out1142 : List Schedule := []

theorem checked1142 : fastSearch 7 11 [3, 0, 1, 5, 7, 6, 4, 2] = out1142 := by decide +kernel

def out1143 : List Schedule := []

theorem checked1143 : fastSearch 7 11 [0, 3, 5, 1, 7, 6, 4, 2] = out1143 := by decide +kernel

def out1144 : List Schedule := []

theorem checked1144 : fastSearch 7 11 [3, 0, 5, 1, 7, 6, 4, 2] = out1144 := by decide +kernel

theorem next1145 : fastNext 7 [0, 3, 1, 5, 2, 4, 6, 7] = [[[0, 3], [1, 5], [2], [4], [6], [7]], [[0, 3], [1], [5], [2, 4], [6], [7]], [[0], [3], [1, 5], [2, 4], [6], [7]], [[0, 3], [1], [5], [2], [4, 6], [7]], [[0], [3], [1, 5], [2], [4, 6], [7]], [[0], [3], [1], [5], [2, 4, 6], [7]], [[0, 3], [1, 5], [2, 4, 6], [7]], [[0, 3], [1, 5], [2, 4], [6, 7]], [[0, 3], [1, 5], [2], [4, 6, 7]], [[0, 3], [1], [5], [2, 4, 6, 7]], [[0], [3], [1, 5], [2, 4, 6, 7]], [[0, 3], [1, 5], [2, 4, 6, 7]]] := by decide +kernel

def out1146 : List Schedule := []

theorem checked1146 : fastSearch 7 11 [3, 0, 2, 1, 5, 6, 4, 7] = out1146 := by decide +kernel

def out1147 : List Schedule := []

theorem checked1147 : fastSearch 7 11 [0, 3, 5, 2, 1, 6, 4, 7] = out1147 := by decide +kernel

def out1148 : List Schedule := []

theorem checked1148 : fastSearch 7 11 [3, 0, 1, 2, 6, 5, 4, 7] = out1148 := by decide +kernel

def out1149 : List Schedule := []

theorem checked1149 : fastSearch 7 11 [0, 3, 1, 6, 5, 2, 4, 7] = out1149 := by decide +kernel

def out1150 : List Schedule := []

theorem checked1150 : fastSearch 7 11 [0, 3, 5, 2, 1, 6, 7, 4] = out1150 := by decide +kernel

def out1151 : List Schedule := []

theorem checked1151 : fastSearch 7 11 [3, 0, 2, 1, 6, 5, 7, 4] = out1151 := by decide +kernel

def out1152 : List Schedule := []

theorem checked1152 : fastSearch 7 11 [0, 3, 1, 6, 5, 2, 7, 4] = out1152 := by decide +kernel

def out1153 : List Schedule := []

theorem checked1153 : fastSearch 7 11 [0, 3, 6, 5, 2, 1, 7, 4] = out1153 := by decide +kernel

def out1154 : List Schedule := []

theorem checked1154 : fastSearch 7 11 [3, 0, 6, 5, 2, 1, 7, 4] = out1154 := by decide +kernel

theorem next1155 : fastNext 7 [0, 3, 1, 2, 5, 6, 4, 7] = [[[0, 3], [1, 2], [5], [6], [4], [7]], [[0, 3], [1], [2, 5], [6], [4], [7]], [[0], [3], [1, 2, 5], [6], [4], [7]], [[0, 3], [1], [2], [5, 6], [4], [7]], [[0], [3], [1, 2], [5, 6], [4], [7]], [[0], [3], [1], [2, 5, 6], [4], [7]], [[0], [3], [1, 2, 5], [6], [4, 7]], [[0, 3], [1, 2], [5, 6], [4, 7]], [[0], [3], [1], [2, 5, 6], [4, 7]], [[0], [3], [1, 2, 5, 6], [4, 7]], [[0, 3], [1, 2, 5, 6], [4, 7]]] := by decide +kernel

def out1156 : List Schedule := []

theorem checked1156 : fastSearch 7 11 [0, 5, 3, 1, 2, 6, 4, 7] = out1156 := by decide +kernel

def out1157 : List Schedule := []

theorem checked1157 : fastSearch 7 10 [1, 3, 0, 6, 5, 2, 4, 7] = out1157 := by decide +kernel

def out1158 : List Schedule := []

theorem checked1158 : fastSearch 7 10 [1, 0, 6, 5, 3, 2, 4, 7] = out1158 := by decide +kernel

def out1159 : List Schedule := []

theorem checked1159 : fastSearch 7 10 [1, 3, 0, 5, 6, 4, 2, 7] = out1159 := by decide +kernel

end MarkedDeterminantCoverage7
