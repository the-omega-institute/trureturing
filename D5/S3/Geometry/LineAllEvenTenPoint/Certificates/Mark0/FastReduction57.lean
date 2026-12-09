/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction57
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction57.checked1140
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1140 : List Schedule := []

theorem checked1140 : fastSearch 0 11 [0, 1, 4, 2, 7, 6, 3, 5] = out1140 := by decide +kernel

def out1141 : List Schedule := []

theorem checked1141 : fastSearch 0 11 [1, 0, 4, 2, 7, 6, 3, 5] = out1141 := by decide +kernel

def out1142 : List Schedule := []

theorem checked1142 : fastSearch 0 11 [4, 1, 0, 2, 7, 6, 3, 5] = out1142 := by decide +kernel

def out1143 : List Schedule := []

theorem checked1143 : fastSearch 0 11 [1, 0, 4, 7, 6, 3, 2, 5] = out1143 := by decide +kernel

def out1144 : List Schedule := []

theorem checked1144 : fastSearch 0 11 [4, 1, 0, 7, 6, 3, 2, 5] = out1144 := by decide +kernel

theorem next1145 : fastNext 0 [0, 1, 4, 2, 3, 6, 7, 5] = [[[0], [1, 4], [2, 3], [6], [7], [5]], [[0], [1, 4], [2], [3, 6], [7], [5]], [[0], [1], [4], [2, 3, 6], [7], [5]], [[0, 1], [4], [2, 3, 6], [7], [5]], [[0, 1, 4], [2, 3, 6], [7], [5]], [[0], [1, 4], [2], [3], [6, 7], [5]], [[0], [1], [4], [2, 3], [6, 7], [5]], [[0, 1, 4], [2, 3], [6, 7], [5]], [[0], [1], [4], [2], [3, 6, 7], [5]], [[0, 1], [4], [2], [3, 6, 7], [5]], [[0, 1, 4], [2], [3, 6, 7], [5]], [[0, 1], [4], [2, 3, 6, 7], [5]], [[0, 1, 4], [2, 3, 6, 7], [5]]] := by decide +kernel

def out1146 : List Schedule := []

theorem checked1146 : fastSearch 0 12 [4, 2, 1, 0, 3, 6, 7, 5] = out1146 := by decide +kernel

def out1147 : List Schedule := []

theorem checked1147 : fastSearch 0 11 [0, 1, 6, 4, 2, 3, 7, 5] = out1147 := by decide +kernel

def out1148 : List Schedule := []

theorem checked1148 : fastSearch 0 11 [1, 0, 6, 4, 2, 3, 7, 5] = out1148 := by decide +kernel

def out1149 : List Schedule := []

theorem checked1149 : fastSearch 0 11 [6, 4, 2, 1, 0, 3, 7, 5] = out1149 := by decide +kernel

def out1150 : List Schedule := []

theorem checked1150 : fastSearch 0 10 [2, 0, 6, 4, 1, 7, 3, 5] = out1150 := by decide +kernel

def out1151 : List Schedule := []

theorem checked1151 : fastSearch 0 10 [0, 2, 4, 1, 7, 6, 3, 5] = out1151 := by decide +kernel

def out1152 : List Schedule := []

theorem checked1152 : fastSearch 0 10 [0, 2, 1, 7, 6, 4, 3, 5] = out1152 := by decide +kernel

def out1153 : List Schedule := []

theorem checked1153 : fastSearch 0 10 [2, 0, 1, 7, 6, 4, 3, 5] = out1153 := by decide +kernel

def out1154 : List Schedule := []

theorem checked1154 : fastSearch 0 10 [2, 0, 7, 6, 4, 1, 3, 5] = out1154 := by decide +kernel

def out1155 : List Schedule := []

theorem checked1155 : fastSearch 0 10 [0, 2, 4, 1, 6, 7, 5, 3] = out1155 := by decide +kernel

def out1156 : List Schedule := []

theorem checked1156 : fastSearch 0 10 [0, 2, 1, 6, 4, 7, 5, 3] = out1156 := by decide +kernel

def out1157 : List Schedule := []

theorem checked1157 : fastSearch 0 10 [0, 2, 1, 4, 7, 6, 5, 3] = out1157 := by decide +kernel

def out1158 : List Schedule := []

theorem checked1158 : fastSearch 0 10 [2, 0, 4, 1, 7, 6, 5, 3] = out1158 := by decide +kernel

def out1159 : List Schedule := []

theorem checked1159 : fastSearch 0 10 [2, 0, 7, 6, 4, 1, 5, 3] = out1159 := by decide +kernel

end MarkedDeterminantCoverage0
