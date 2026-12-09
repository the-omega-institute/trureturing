/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction59
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction59.checked1180
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1180 : List Schedule := []

theorem checked1180 : fastSearch 0 10 [2, 1, 0, 6, 7, 4, 5, 3] = out1180 := by decide +kernel

def out1181 : List Schedule := []

theorem checked1181 : fastSearch 0 10 [1, 0, 6, 2, 7, 4, 5, 3] = out1181 := by decide +kernel

def out1182 : List Schedule := []

theorem checked1182 : fastSearch 0 10 [0, 6, 2, 1, 7, 4, 5, 3] = out1182 := by decide +kernel

def out1183 : List Schedule := []

theorem checked1183 : fastSearch 0 10 [6, 2, 1, 0, 7, 4, 5, 3] = out1183 := by decide +kernel

theorem next1184 : fastNext 0 [0, 1, 2, 6, 4, 7, 3, 5] = [[[0], [1, 2, 6], [4], [7], [3], [5]], [[0], [1, 2], [6], [4, 7], [3], [5]], [[0], [1], [2, 6], [4, 7], [3], [5]], [[0, 1, 2, 6], [4, 7], [3], [5]], [[0], [1, 2], [6], [4], [7], [3, 5]], [[0], [1], [2, 6], [4], [7], [3, 5]], [[0, 1, 2, 6], [4], [7], [3, 5]], [[0], [1], [2], [6], [4, 7], [3, 5]], [[0, 1, 2], [6], [4, 7], [3, 5]], [[0, 1], [2, 6], [4, 7], [3, 5]], [[0], [1, 2, 6], [4, 7], [3, 5]], [[0, 1, 2, 6], [4, 7], [3, 5]]] := by decide +kernel

def out1185 : List Schedule := []

theorem checked1185 : fastSearch 0 11 [2, 1, 0, 6, 4, 7, 3, 5] = out1185 := by decide +kernel

def out1186 : List Schedule := []

theorem checked1186 : fastSearch 0 11 [6, 4, 2, 1, 0, 7, 3, 5] = out1186 := by decide +kernel

theorem next1187 : fastNext 0 [0, 1, 2, 4, 6, 3, 7, 5] = [[[0], [1, 2, 4], [6], [3], [7], [5]], [[0], [1, 2], [4, 6], [3], [7], [5]], [[0], [1], [2, 4, 6], [3], [7], [5]], [[0, 1], [2, 4, 6], [3], [7], [5]], [[0, 1, 2, 4, 6], [3], [7], [5]], [[0], [1, 2], [4], [6], [3, 7], [5]], [[0], [1], [2, 4], [6], [3, 7], [5]], [[0, 1, 2, 4], [6], [3, 7], [5]], [[0], [1], [2], [4, 6], [3, 7], [5]], [[0, 1, 2], [4, 6], [3, 7], [5]], [[0, 1, 2, 4, 6], [3, 7], [5]]] := by decide +kernel

def out1188 : List Schedule := []

theorem checked1188 : fastSearch 0 12 [2, 1, 0, 4, 6, 3, 7, 5] = out1188 := by decide +kernel

def out1189 : List Schedule := []

theorem checked1189 : fastSearch 0 12 [1, 0, 4, 2, 6, 3, 7, 5] = out1189 := by decide +kernel

def out1190 : List Schedule := []

theorem checked1190 : fastSearch 0 12 [0, 4, 2, 1, 6, 3, 7, 5] = out1190 := by decide +kernel

def out1191 : List Schedule := []

theorem checked1191 : fastSearch 0 12 [4, 2, 1, 0, 6, 3, 7, 5] = out1191 := by decide +kernel

theorem next1192 : fastNext 0 [0, 1, 2, 4, 3, 6, 5, 7] = [[[0], [1, 2, 4], [3], [6], [5], [7]], [[0], [1, 2], [4], [3, 6], [5], [7]], [[0], [1], [2, 4], [3, 6], [5], [7]], [[0, 1, 2, 4], [3, 6], [5], [7]], [[0], [1, 2], [4], [3], [6], [5, 7]], [[0], [1], [2, 4], [3], [6], [5, 7]], [[0, 1, 2, 4], [3], [6], [5, 7]], [[0], [1], [2], [4], [3, 6], [5, 7]], [[0, 1, 2], [4], [3, 6], [5, 7]], [[0, 1], [2, 4], [3, 6], [5, 7]], [[0], [1, 2, 4], [3, 6], [5, 7]], [[0, 1, 2, 4], [3, 6], [5, 7]]] := by decide +kernel

def out1193 : List Schedule := []

theorem checked1193 : fastSearch 0 13 [2, 1, 0, 4, 3, 6, 5, 7] = out1193 := by decide +kernel

def out1194 : List Schedule := []

theorem checked1194 : fastSearch 0 13 [4, 3, 2, 1, 0, 6, 5, 7] = out1194 := by decide +kernel

def out1195 : List Schedule := []

theorem checked1195 : fastSearch 0 10 [0, 6, 2, 5, 1, 3, 4, 7] = out1195 := by decide +kernel

def out1196 : List Schedule := []

theorem checked1196 : fastSearch 0 10 [0, 2, 6, 5, 1, 4, 3, 7] = out1196 := by decide +kernel

def out1197 : List Schedule := []

theorem checked1197 : fastSearch 0 10 [6, 2, 0, 5, 1, 4, 3, 7] = out1197 := by decide +kernel

def out1198 : List Schedule := []

theorem checked1198 : fastSearch 0 10 [0, 6, 2, 1, 5, 3, 7, 4] = out1198 := by decide +kernel

def out1199 : List Schedule := []

theorem checked1199 : fastSearch 0 10 [6, 2, 0, 5, 1, 3, 7, 4] = out1199 := by decide +kernel

end MarkedDeterminantCoverage0
