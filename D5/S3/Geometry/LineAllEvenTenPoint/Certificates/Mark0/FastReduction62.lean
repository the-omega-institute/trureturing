/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction62
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction62.next1240
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next1240 : fastNext 0 [0, 1, 2, 6, 3, 5, 7, 4] = [[[0], [1, 2, 6], [3], [5], [7], [4]], [[0], [1, 2], [6], [3, 5], [7], [4]], [[0], [1], [2, 6], [3, 5], [7], [4]], [[0, 1, 2, 6], [3, 5], [7], [4]], [[0], [1, 2], [6], [3], [5, 7], [4]], [[0], [1], [2, 6], [3], [5, 7], [4]], [[0, 1, 2, 6], [3], [5, 7], [4]], [[0], [1], [2], [6], [3, 5, 7], [4]], [[0, 1], [2], [6], [3, 5, 7], [4]], [[0, 1, 2], [6], [3, 5, 7], [4]], [[0], [1, 2, 6], [3, 5, 7], [4]], [[0, 1, 2, 6], [3, 5, 7], [4]]] := by decide +kernel

def out1241 : List Schedule := []

theorem checked1241 : fastSearch 0 12 [2, 1, 0, 6, 3, 5, 7, 4] = out1241 := by decide +kernel

def out1242 : List Schedule := []

theorem checked1242 : fastSearch 0 12 [6, 3, 2, 1, 0, 5, 7, 4] = out1242 := by decide +kernel

theorem next1243 : fastNext 0 [0, 1, 2, 3, 6, 5, 4, 7] = [[[0], [1, 2, 3], [6], [5], [4], [7]], [[0], [1, 2], [3, 6], [5], [4], [7]], [[0], [1], [2, 3, 6], [5], [4], [7]], [[0, 1], [2, 3, 6], [5], [4], [7]], [[0, 1, 2, 3, 6], [5], [4], [7]], [[0], [1, 2], [3], [6], [5], [4, 7]], [[0], [1], [2, 3], [6], [5], [4, 7]], [[0, 1, 2, 3], [6], [5], [4, 7]], [[0], [1], [2], [3, 6], [5], [4, 7]], [[0, 1, 2], [3, 6], [5], [4, 7]], [[0, 1, 2, 3, 6], [5], [4, 7]]] := by decide +kernel

def out1244 : List Schedule := []

theorem checked1244 : fastSearch 0 13 [1, 0, 2, 3, 6, 5, 4, 7] = out1244 := by decide +kernel

def out1245 : List Schedule := []

theorem checked1245 : fastSearch 0 13 [2, 1, 0, 3, 6, 5, 4, 7] = out1245 := by decide +kernel

def out1246 : List Schedule := []

theorem checked1246 : fastSearch 0 13 [0, 3, 2, 1, 6, 5, 4, 7] = out1246 := by decide +kernel

def out1247 : List Schedule := []

theorem checked1247 : fastSearch 0 13 [3, 2, 1, 0, 6, 5, 4, 7] = out1247 := by decide +kernel

def out1248 : List Schedule := []

theorem checked1248 : fastSearch 0 13 [1, 0, 2, 6, 5, 4, 3, 7] = out1248 := by decide +kernel

def out1249 : List Schedule := []

theorem checked1249 : fastSearch 0 13 [2, 1, 0, 6, 5, 4, 3, 7] = out1249 := by decide +kernel

def out1250 : List Schedule := []

theorem checked1250 : fastSearch 0 13 [0, 1, 6, 5, 4, 3, 2, 7] = out1250 := by decide +kernel

def out1251 : List Schedule := []

theorem checked1251 : fastSearch 0 13 [1, 0, 6, 5, 4, 3, 2, 7] = out1251 := by decide +kernel

def out1252 : List Schedule := []

theorem checked1252 : fastSearch 0 13 [0, 6, 5, 4, 3, 2, 1, 7] = out1252 := by decide +kernel

def out1253 : List Schedule := []

theorem checked1253 : fastSearch 0 13 [6, 5, 4, 3, 2, 1, 0, 7] = out1253 := by decide +kernel

def out1254 : List Schedule := []

theorem checked1254 : fastSearch 0 11 [0, 4, 2, 3, 5, 1, 7, 6] = out1254 := by decide +kernel

def out1255 : List Schedule := []

theorem checked1255 : fastSearch 0 11 [0, 4, 2, 3, 1, 7, 5, 6] = out1255 := by decide +kernel

def out1256 : List Schedule := []

theorem checked1256 : fastSearch 0 11 [0, 2, 4, 3, 7, 5, 1, 6] = out1256 := by decide +kernel

def out1257 : List Schedule := []

theorem checked1257 : fastSearch 0 11 [2, 0, 4, 3, 7, 5, 1, 6] = out1257 := by decide +kernel

def out1258 : List Schedule := []

theorem checked1258 : fastSearch 0 11 [4, 2, 0, 3, 7, 5, 1, 6] = out1258 := by decide +kernel

theorem next1259 : fastNext 0 [0, 2, 4, 3, 1, 5, 7, 6] = [[[0], [2, 4], [3], [1, 5], [7], [6]], [[0], [2, 4], [3], [1], [5, 7], [6]], [[0], [2], [4], [3], [1, 5, 7], [6]], [[0, 2], [4], [3], [1, 5, 7], [6]], [[0, 2, 4], [3], [1, 5, 7], [6]]] := by decide +kernel

end MarkedDeterminantCoverage0
