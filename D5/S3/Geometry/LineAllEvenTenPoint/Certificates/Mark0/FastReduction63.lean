/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction63
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction63.checked1260
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1260 : List Schedule := []

theorem checked1260 : fastSearch 0 12 [2, 0, 4, 3, 1, 5, 7, 6] = out1260 := by decide +kernel

def out1261 : List Schedule := []

theorem checked1261 : fastSearch 0 12 [2, 0, 1, 5, 4, 3, 7, 6] = out1261 := by decide +kernel

def out1262 : List Schedule := []

theorem checked1262 : fastSearch 0 12 [2, 0, 5, 4, 3, 1, 7, 6] = out1262 := by decide +kernel

def out1263 : List Schedule := []

theorem checked1263 : fastSearch 0 10 [0, 3, 4, 2, 7, 1, 5, 6] = out1263 := by decide +kernel

def out1264 : List Schedule := []

theorem checked1264 : fastSearch 0 10 [0, 3, 2, 4, 7, 1, 6, 5] = out1264 := by decide +kernel

def out1265 : List Schedule := []

theorem checked1265 : fastSearch 0 10 [3, 0, 4, 2, 7, 1, 6, 5] = out1265 := by decide +kernel

theorem next1266 : fastNext 0 [0, 3, 2, 4, 1, 7, 5, 6] = [[[0], [3], [2, 4], [1, 7], [5], [6]], [[0], [3], [2, 4], [1], [7], [5, 6]], [[0], [3], [2], [4], [1, 7], [5, 6]], [[0, 3], [2, 4], [1, 7], [5, 6]]] := by decide +kernel

def out1267 : List Schedule := []

theorem checked1267 : fastSearch 0 10 [0, 3, 2, 7, 1, 5, 4, 6] = out1267 := by decide +kernel

def out1268 : List Schedule := []

theorem checked1268 : fastSearch 0 10 [0, 3, 2, 7, 1, 4, 6, 5] = out1268 := by decide +kernel

def out1269 : List Schedule := []

theorem checked1269 : fastSearch 0 10 [0, 3, 2, 1, 7, 6, 5, 4] = out1269 := by decide +kernel

theorem next1270 : fastNext 0 [0, 3, 2, 1, 7, 4, 5, 6] = [[[0], [3], [2], [1, 7], [4, 5], [6]], [[0], [3], [2], [1, 7], [4], [5, 6]], [[0], [3], [2], [1], [7], [4, 5, 6]], [[0, 3], [2], [1], [7], [4, 5, 6]]] := by decide +kernel

def out1271 : List Schedule := []

theorem checked1271 : fastSearch 0 10 [0, 7, 3, 2, 4, 1, 5, 6] = out1271 := by decide +kernel

def out1272 : List Schedule := []

theorem checked1272 : fastSearch 0 10 [0, 3, 2, 7, 4, 5, 1, 6] = out1272 := by decide +kernel

def out1273 : List Schedule := []

theorem checked1273 : fastSearch 0 10 [0, 2, 7, 3, 4, 5, 1, 6] = out1273 := by decide +kernel

def out1274 : List Schedule := []

theorem checked1274 : fastSearch 0 10 [7, 3, 2, 0, 4, 5, 1, 6] = out1274 := by decide +kernel

def out1275 : List Schedule := []

theorem checked1275 : fastSearch 0 10 [0, 3, 2, 7, 4, 1, 6, 5] = out1275 := by decide +kernel

def out1276 : List Schedule := []

theorem checked1276 : fastSearch 0 10 [0, 2, 7, 3, 4, 1, 6, 5] = out1276 := by decide +kernel

def out1277 : List Schedule := []

theorem checked1277 : fastSearch 0 10 [7, 3, 2, 0, 4, 1, 6, 5] = out1277 := by decide +kernel

def out1278 : List Schedule := []

theorem checked1278 : fastSearch 0 10 [0, 2, 3, 7, 4, 6, 5, 1] = out1278 := by decide +kernel

def out1279 : List Schedule := []

theorem checked1279 : fastSearch 0 10 [2, 0, 3, 7, 4, 6, 5, 1] = out1279 := by decide +kernel

end MarkedDeterminantCoverage0
