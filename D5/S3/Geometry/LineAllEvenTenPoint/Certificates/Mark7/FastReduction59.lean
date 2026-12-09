/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction59
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction59.checked1180
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1180 : List Schedule := []

theorem checked1180 : fastSearch 7 10 [3, 0, 6, 5, 1, 7, 4, 2] = out1180 := by decide +kernel

theorem next1181 : fastNext 7 [0, 3, 1, 5, 6, 2, 4, 7] = [[[0, 3], [1, 5], [6], [2], [4], [7]], [[0, 3], [1], [5, 6], [2], [4], [7]], [[0], [3], [1, 5, 6], [2], [4], [7]], [[0, 3], [1], [5], [6], [2, 4], [7]], [[0], [3], [1, 5], [6], [2, 4], [7]], [[0], [3], [1], [5, 6], [2, 4], [7]], [[0, 3], [1, 5, 6], [2, 4], [7]], [[0], [3], [1, 5, 6], [2], [4, 7]], [[0, 3], [1, 5], [6], [2, 4, 7]], [[0, 3], [1], [5, 6], [2, 4, 7]], [[0], [3], [1, 5, 6], [2, 4, 7]], [[0, 3], [1, 5, 6], [2, 4, 7]]] := by decide +kernel

def out1182 : List Schedule := []

theorem checked1182 : fastSearch 7 10 [1, 0, 5, 6, 3, 2, 4, 7] = out1182 := by decide +kernel

def out1183 : List Schedule := []

theorem checked1183 : fastSearch 7 10 [0, 5, 1, 6, 3, 2, 4, 7] = out1183 := by decide +kernel

def out1184 : List Schedule := []

theorem checked1184 : fastSearch 7 10 [0, 5, 1, 3, 6, 4, 2, 7] = out1184 := by decide +kernel

def out1185 : List Schedule := []

theorem checked1185 : fastSearch 7 10 [0, 1, 5, 6, 3, 4, 2, 7] = out1185 := by decide +kernel

def out1186 : List Schedule := []

theorem checked1186 : fastSearch 7 10 [5, 1, 0, 6, 3, 4, 2, 7] = out1186 := by decide +kernel

def out1187 : List Schedule := []

theorem checked1187 : fastSearch 7 10 [5, 1, 0, 3, 6, 2, 7, 4] = out1187 := by decide +kernel

def out1188 : List Schedule := []

theorem checked1188 : fastSearch 7 10 [5, 1, 0, 3, 6, 7, 4, 2] = out1188 := by decide +kernel

def out1189 : List Schedule := []

theorem checked1189 : fastSearch 7 10 [1, 0, 5, 6, 3, 7, 4, 2] = out1189 := by decide +kernel

def out1190 : List Schedule := []

theorem checked1190 : fastSearch 7 10 [0, 5, 1, 6, 3, 7, 4, 2] = out1190 := by decide +kernel

def out1191 : List Schedule := []

theorem checked1191 : fastSearch 7 10 [5, 1, 0, 6, 3, 7, 4, 2] = out1191 := by decide +kernel

theorem next1192 : fastNext 7 [0, 1, 5, 3, 6, 2, 4, 7] = [[[0, 1, 5], [3], [6], [2], [4], [7]], [[0, 1], [5], [3, 6], [2], [4], [7]], [[0], [1, 5], [3, 6], [2], [4], [7]], [[0, 1], [5], [3], [6], [2, 4], [7]], [[0], [1, 5], [3], [6], [2, 4], [7]], [[0], [1], [5], [3, 6], [2, 4], [7]], [[0, 1, 5], [3, 6], [2, 4], [7]], [[0, 1, 5], [3], [6], [2], [4, 7]], [[0, 1, 5], [3], [6], [2, 4, 7]], [[0, 1], [5], [3, 6], [2, 4, 7]], [[0], [1, 5], [3, 6], [2, 4, 7]], [[0, 1, 5], [3, 6], [2, 4, 7]]] := by decide +kernel

def out1193 : List Schedule := []

theorem checked1193 : fastSearch 7 11 [3, 1, 0, 5, 2, 6, 7, 4] = out1193 := by decide +kernel

def out1194 : List Schedule := []

theorem checked1194 : fastSearch 7 11 [0, 5, 3, 1, 2, 6, 7, 4] = out1194 := by decide +kernel

def out1195 : List Schedule := []

theorem checked1195 : fastSearch 7 11 [5, 3, 1, 0, 2, 6, 7, 4] = out1195 := by decide +kernel

def out1196 : List Schedule := []

theorem checked1196 : fastSearch 7 11 [1, 0, 5, 3, 6, 2, 7, 4] = out1196 := by decide +kernel

def out1197 : List Schedule := []

theorem checked1197 : fastSearch 7 11 [5, 3, 1, 0, 6, 2, 7, 4] = out1197 := by decide +kernel

theorem next1198 : fastNext 7 [0, 1, 3, 5, 2, 6, 4, 7] = [[[0, 1, 3], [5], [2], [6], [4], [7]], [[0, 1], [3, 5], [2], [6], [4], [7]], [[0], [1, 3, 5], [2], [6], [4], [7]], [[0, 1], [3], [5], [2, 6], [4], [7]], [[0], [1, 3], [5], [2, 6], [4], [7]], [[0], [1], [3, 5], [2, 6], [4], [7]], [[0, 1, 3], [5], [2], [6], [4, 7]], [[0], [1, 3, 5], [2], [6], [4, 7]], [[0, 1, 3, 5], [2], [6], [4, 7]], [[0, 1], [3, 5], [2, 6], [4, 7]], [[0, 1, 3, 5], [2, 6], [4, 7]]] := by decide +kernel

def out1199 : List Schedule := []

theorem checked1199 : fastSearch 7 12 [3, 1, 0, 5, 2, 6, 4, 7] = out1199 := by decide +kernel

end MarkedDeterminantCoverage7
