/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction62
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction62.checked1240
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1240 : List Schedule := []

theorem checked1240 : fastSearch 7 11 [0, 5, 1, 2, 6, 4, 3, 7] = out1240 := by decide +kernel

def out1241 : List Schedule := []

theorem checked1241 : fastSearch 7 11 [0, 1, 5, 6, 4, 2, 3, 7] = out1241 := by decide +kernel

def out1242 : List Schedule := []

theorem checked1242 : fastSearch 7 11 [5, 1, 0, 6, 4, 2, 3, 7] = out1242 := by decide +kernel

def out1243 : List Schedule := []

theorem checked1243 : fastSearch 7 11 [5, 1, 0, 2, 4, 6, 7, 3] = out1243 := by decide +kernel

def out1244 : List Schedule := []

theorem checked1244 : fastSearch 7 11 [0, 1, 5, 6, 4, 2, 7, 3] = out1244 := by decide +kernel

def out1245 : List Schedule := []

theorem checked1245 : fastSearch 7 11 [5, 1, 0, 6, 4, 2, 7, 3] = out1245 := by decide +kernel

theorem next1246 : fastNext 7 [0, 1, 5, 2, 4, 6, 3, 7] = [[[0, 1, 5], [2], [4], [6], [3], [7]], [[0, 1], [5], [2, 4], [6], [3], [7]], [[0], [1, 5], [2, 4], [6], [3], [7]], [[0, 1], [5], [2], [4, 6], [3], [7]], [[0], [1, 5], [2], [4, 6], [3], [7]], [[0], [1], [5], [2, 4, 6], [3], [7]], [[0, 1, 5], [2, 4, 6], [3], [7]], [[0, 1, 5], [2], [4], [6], [3, 7]], [[0], [1], [5], [2, 4, 6], [3, 7]], [[0, 1, 5], [2, 4, 6], [3, 7]]] := by decide +kernel

def out1247 : List Schedule := []

theorem checked1247 : fastSearch 7 12 [0, 5, 2, 1, 4, 3, 7, 6] = out1247 := by decide +kernel

def out1248 : List Schedule := []

theorem checked1248 : fastSearch 7 12 [5, 2, 1, 0, 4, 3, 7, 6] = out1248 := by decide +kernel

def out1249 : List Schedule := []

theorem checked1249 : fastSearch 7 12 [2, 1, 0, 5, 4, 7, 6, 3] = out1249 := by decide +kernel

def out1250 : List Schedule := []

theorem checked1250 : fastSearch 7 12 [1, 0, 5, 2, 4, 7, 6, 3] = out1250 := by decide +kernel

def out1251 : List Schedule := []

theorem checked1251 : fastSearch 7 12 [0, 5, 2, 1, 4, 7, 6, 3] = out1251 := by decide +kernel

def out1252 : List Schedule := []

theorem checked1252 : fastSearch 7 12 [5, 2, 1, 0, 4, 7, 6, 3] = out1252 := by decide +kernel

theorem next1253 : fastNext 7 [0, 1, 2, 5, 4, 3, 6, 7] = [[[0, 1, 2], [5], [4], [3], [6], [7]], [[0, 1], [2, 5], [4], [3], [6], [7]], [[0], [1, 2, 5], [4], [3], [6], [7]], [[0, 1], [2], [5], [4], [3, 6], [7]], [[0], [1, 2], [5], [4], [3, 6], [7]], [[0], [1], [2, 5], [4], [3, 6], [7]], [[0, 1, 2], [5], [4], [3], [6, 7]], [[0], [1, 2, 5], [4], [3], [6, 7]], [[0, 1, 2, 5], [4], [3], [6, 7]], [[0, 1, 2], [5], [4], [3, 6, 7]], [[0, 1], [2, 5], [4], [3, 6, 7]], [[0], [1, 2, 5], [4], [3, 6, 7]], [[0, 1, 2, 5], [4], [3, 6, 7]]] := by decide +kernel

def out1254 : List Schedule := []

theorem checked1254 : fastSearch 7 13 [2, 1, 0, 5, 4, 3, 6, 7] = out1254 := by decide +kernel

def out1255 : List Schedule := []

theorem checked1255 : fastSearch 7 13 [0, 5, 4, 3, 2, 1, 6, 7] = out1255 := by decide +kernel

def out1256 : List Schedule := []

theorem checked1256 : fastSearch 7 13 [5, 4, 3, 2, 1, 0, 6, 7] = out1256 := by decide +kernel

def out1257 : List Schedule := []

theorem checked1257 : fastSearch 7 11 [3, 1, 2, 4, 0, 6, 5, 7] = out1257 := by decide +kernel

def out1258 : List Schedule := []

theorem checked1258 : fastSearch 7 11 [3, 1, 2, 0, 6, 4, 5, 7] = out1258 := by decide +kernel

def out1259 : List Schedule := []

theorem checked1259 : fastSearch 7 11 [1, 3, 2, 6, 4, 0, 5, 7] = out1259 := by decide +kernel

end MarkedDeterminantCoverage7
