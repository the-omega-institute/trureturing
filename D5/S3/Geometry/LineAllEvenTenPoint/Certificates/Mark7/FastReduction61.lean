/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction61
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction61.next1220
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next1220 : fastNext 7 [1, 0, 5, 2, 4, 3, 6, 7] = [[[1], [0, 5], [2, 4], [3], [6], [7]], [[1], [0, 5], [2], [4], [3, 6], [7]], [[1], [0], [5], [2, 4], [3, 6], [7]], [[1], [0, 5], [2, 4], [3, 6, 7]]] := by decide +kernel

def out1221 : List Schedule := []

theorem checked1221 : fastSearch 7 11 [5, 0, 2, 4, 1, 3, 6, 7] = out1221 := by decide +kernel

def out1222 : List Schedule := []

theorem checked1222 : fastSearch 7 11 [5, 0, 2, 1, 4, 6, 3, 7] = out1222 := by decide +kernel

def out1223 : List Schedule := []

theorem checked1223 : fastSearch 7 11 [0, 5, 2, 4, 1, 6, 3, 7] = out1223 := by decide +kernel

def out1224 : List Schedule := []

theorem checked1224 : fastSearch 7 11 [5, 0, 2, 4, 1, 7, 6, 3] = out1224 := by decide +kernel

theorem next1225 : fastNext 7 [0, 5, 2, 1, 4, 3, 6, 7] = [[[0, 5], [2], [1, 4], [3], [6], [7]], [[0, 5], [2], [1], [4], [3, 6], [7]], [[0], [5], [2], [1, 4], [3, 6], [7]], [[0, 5], [2], [1, 4], [3, 6, 7]]] := by decide +kernel

def out1226 : List Schedule := []

theorem checked1226 : fastSearch 7 11 [1, 5, 2, 0, 4, 6, 3, 7] = out1226 := by decide +kernel

def out1227 : List Schedule := []

theorem checked1227 : fastSearch 7 11 [1, 0, 5, 2, 6, 4, 3, 7] = out1227 := by decide +kernel

def out1228 : List Schedule := []

theorem checked1228 : fastSearch 7 11 [1, 5, 2, 0, 4, 6, 7, 3] = out1228 := by decide +kernel

theorem next1229 : fastNext 7 [1, 0, 2, 5, 4, 6, 3, 7] = [[[1], [0, 2, 5], [4], [6], [3], [7]], [[1], [0, 2], [5], [4, 6], [3], [7]], [[1], [0], [2, 5], [4, 6], [3], [7]], [[1], [0, 2, 5], [4], [6], [3, 7]]] := by decide +kernel

def out1230 : List Schedule := []

theorem checked1230 : fastSearch 7 11 [2, 0, 5, 1, 4, 6, 3, 7] = out1230 := by decide +kernel

def out1231 : List Schedule := []

theorem checked1231 : fastSearch 7 11 [0, 2, 5, 1, 6, 4, 3, 7] = out1231 := by decide +kernel

def out1232 : List Schedule := []

theorem checked1232 : fastSearch 7 11 [2, 0, 5, 1, 6, 4, 7, 3] = out1232 := by decide +kernel

theorem next1233 : fastNext 7 [0, 2, 1, 5, 4, 6, 3, 7] = [[[0, 2], [1, 5], [4], [6], [3], [7]], [[0, 2], [1], [5], [4, 6], [3], [7]], [[0], [2], [1, 5], [4, 6], [3], [7]], [[0, 2], [1, 5], [4, 6], [3, 7]]] := by decide +kernel

def out1234 : List Schedule := []

theorem checked1234 : fastSearch 7 11 [5, 1, 0, 2, 4, 6, 3, 7] = out1234 := by decide +kernel

def out1235 : List Schedule := []

theorem checked1235 : fastSearch 7 10 [5, 0, 4, 1, 2, 6, 3, 7] = out1235 := by decide +kernel

def out1236 : List Schedule := []

theorem checked1236 : fastSearch 7 10 [5, 0, 1, 4, 6, 2, 3, 7] = out1236 := by decide +kernel

def out1237 : List Schedule := []

theorem checked1237 : fastSearch 7 10 [0, 5, 4, 1, 6, 2, 3, 7] = out1237 := by decide +kernel

def out1238 : List Schedule := []

theorem checked1238 : fastSearch 7 10 [5, 0, 4, 1, 6, 2, 7, 3] = out1238 := by decide +kernel

theorem next1239 : fastNext 7 [0, 5, 1, 4, 2, 6, 3, 7] = [[[0, 5], [1, 4], [2], [6], [3], [7]], [[0, 5], [1], [4], [2, 6], [3], [7]], [[0], [5], [1, 4], [2, 6], [3], [7]], [[0, 5], [1, 4], [2, 6], [3, 7]]] := by decide +kernel

end MarkedDeterminantCoverage7
