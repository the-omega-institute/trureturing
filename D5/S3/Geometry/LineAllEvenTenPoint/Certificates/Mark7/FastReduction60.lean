/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction60
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction60.checked1200
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1200 : List Schedule := []

theorem checked1200 : fastSearch 7 12 [3, 1, 0, 2, 5, 4, 7, 6] = out1200 := by decide +kernel

def out1201 : List Schedule := []

theorem checked1201 : fastSearch 7 12 [3, 1, 0, 2, 5, 7, 6, 4] = out1201 := by decide +kernel

def out1202 : List Schedule := []

theorem checked1202 : fastSearch 7 12 [1, 0, 3, 5, 2, 7, 6, 4] = out1202 := by decide +kernel

def out1203 : List Schedule := []

theorem checked1203 : fastSearch 7 12 [0, 3, 1, 5, 2, 7, 6, 4] = out1203 := by decide +kernel

def out1204 : List Schedule := []

theorem checked1204 : fastSearch 7 12 [3, 1, 0, 5, 2, 7, 6, 4] = out1204 := by decide +kernel

theorem next1205 : fastNext 7 [0, 1, 3, 2, 5, 4, 6, 7] = [[[0, 1, 3], [2], [5], [4], [6], [7]], [[0, 1], [3], [2, 5], [4], [6], [7]], [[0], [1, 3], [2, 5], [4], [6], [7]], [[0, 1], [3], [2], [5], [4, 6], [7]], [[0], [1, 3], [2], [5], [4, 6], [7]], [[0], [1], [3], [2, 5], [4, 6], [7]], [[0, 1, 3], [2, 5], [4, 6], [7]], [[0, 1, 3], [2], [5], [4], [6, 7]], [[0, 1, 3], [2], [5], [4, 6, 7]], [[0, 1], [3], [2, 5], [4, 6, 7]], [[0], [1, 3], [2, 5], [4, 6, 7]], [[0, 1, 3], [2, 5], [4, 6, 7]]] := by decide +kernel

def out1206 : List Schedule := []

theorem checked1206 : fastSearch 7 10 [5, 1, 4, 0, 2, 3, 6, 7] = out1206 := by decide +kernel

def out1207 : List Schedule := []

theorem checked1207 : fastSearch 7 10 [1, 5, 4, 0, 3, 2, 6, 7] = out1207 := by decide +kernel

def out1208 : List Schedule := []

theorem checked1208 : fastSearch 7 10 [5, 1, 0, 4, 2, 6, 3, 7] = out1208 := by decide +kernel

def out1209 : List Schedule := []

theorem checked1209 : fastSearch 7 10 [1, 5, 0, 4, 6, 3, 2, 7] = out1209 := by decide +kernel

def out1210 : List Schedule := []

theorem checked1210 : fastSearch 7 10 [5, 1, 4, 0, 6, 3, 2, 7] = out1210 := by decide +kernel

def out1211 : List Schedule := []

theorem checked1211 : fastSearch 7 10 [5, 1, 4, 0, 3, 2, 7, 6] = out1211 := by decide +kernel

def out1212 : List Schedule := []

theorem checked1212 : fastSearch 7 10 [5, 1, 4, 0, 2, 7, 6, 3] = out1212 := by decide +kernel

def out1213 : List Schedule := []

theorem checked1213 : fastSearch 7 10 [5, 1, 0, 4, 7, 6, 3, 2] = out1213 := by decide +kernel

def out1214 : List Schedule := []

theorem checked1214 : fastSearch 7 10 [1, 5, 4, 0, 7, 6, 3, 2] = out1214 := by decide +kernel

def out1215 : List Schedule := []

theorem checked1215 : fastSearch 7 10 [5, 1, 4, 0, 7, 6, 3, 2] = out1215 := by decide +kernel

theorem next1216 : fastNext 7 [1, 5, 0, 4, 2, 3, 6, 7] = [[[1, 5], [0, 4], [2], [3], [6], [7]], [[1, 5], [0], [4], [2, 3], [6], [7]], [[1], [5], [0, 4], [2, 3], [6], [7]], [[1, 5], [0], [4], [2], [3, 6], [7]], [[1], [5], [0, 4], [2], [3, 6], [7]], [[1], [5], [0], [4], [2, 3, 6], [7]], [[1, 5], [0, 4], [2, 3, 6], [7]], [[1, 5], [0, 4], [2, 3], [6, 7]], [[1, 5], [0, 4], [2], [3, 6, 7]], [[1, 5], [0], [4], [2, 3, 6, 7]], [[1], [5], [0, 4], [2, 3, 6, 7]], [[1, 5], [0, 4], [2, 3, 6, 7]]] := by decide +kernel

def out1217 : List Schedule := []

theorem checked1217 : fastSearch 7 11 [1, 5, 0, 2, 4, 6, 3, 7] = out1217 := by decide +kernel

def out1218 : List Schedule := []

theorem checked1218 : fastSearch 7 11 [1, 0, 5, 4, 2, 6, 3, 7] = out1218 := by decide +kernel

def out1219 : List Schedule := []

theorem checked1219 : fastSearch 7 11 [1, 5, 0, 4, 2, 7, 6, 3] = out1219 := by decide +kernel

end MarkedDeterminantCoverage7
