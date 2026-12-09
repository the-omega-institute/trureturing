/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction60
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction60.checked1200
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1200 : List Schedule := []

theorem checked1200 : fastSearch 0 10 [0, 2, 6, 1, 5, 7, 4, 3] = out1200 := by decide +kernel

def out1201 : List Schedule := []

theorem checked1201 : fastSearch 0 10 [2, 0, 6, 1, 5, 7, 4, 3] = out1201 := by decide +kernel

def out1202 : List Schedule := []

theorem checked1202 : fastSearch 0 10 [6, 2, 0, 1, 5, 7, 4, 3] = out1202 := by decide +kernel

def out1203 : List Schedule := []

theorem checked1203 : fastSearch 0 10 [0, 6, 2, 5, 1, 7, 4, 3] = out1203 := by decide +kernel

def out1204 : List Schedule := []

theorem checked1204 : fastSearch 0 10 [6, 2, 0, 5, 1, 7, 4, 3] = out1204 := by decide +kernel

theorem next1205 : fastNext 0 [0, 2, 6, 1, 5, 3, 4, 7] = [[[0], [2, 6], [1, 5], [3], [4], [7]], [[0], [2, 6], [1], [5], [3, 4], [7]], [[0], [2], [6], [1, 5], [3, 4], [7]], [[0, 2, 6], [1, 5], [3, 4], [7]], [[0], [2, 6], [1], [5], [3], [4, 7]], [[0], [2], [6], [1, 5], [3], [4, 7]], [[0, 2, 6], [1, 5], [3], [4, 7]], [[0], [2], [6], [1], [5], [3, 4, 7]], [[0, 2], [6], [1], [5], [3, 4, 7]], [[0, 2, 6], [1], [5], [3, 4, 7]], [[0], [2, 6], [1, 5], [3, 4, 7]], [[0, 2, 6], [1, 5], [3, 4, 7]]] := by decide +kernel

def out1206 : List Schedule := []

theorem checked1206 : fastSearch 0 11 [0, 2, 6, 1, 3, 5, 7, 4] = out1206 := by decide +kernel

def out1207 : List Schedule := []

theorem checked1207 : fastSearch 0 11 [0, 2, 1, 6, 5, 3, 7, 4] = out1207 := by decide +kernel

def out1208 : List Schedule := []

theorem checked1208 : fastSearch 0 11 [2, 0, 6, 1, 5, 3, 7, 4] = out1208 := by decide +kernel

theorem next1209 : fastNext 0 [0, 2, 1, 6, 3, 5, 4, 7] = [[[0], [2], [1, 6], [3, 5], [4], [7]], [[0], [2], [1, 6], [3], [5], [4, 7]], [[0], [2], [1], [6], [3, 5], [4, 7]], [[0, 2], [1, 6], [3, 5], [4, 7]]] := by decide +kernel

def out1210 : List Schedule := []

theorem checked1210 : fastSearch 0 11 [0, 6, 1, 3, 5, 2, 4, 7] = out1210 := by decide +kernel

def out1211 : List Schedule := []

theorem checked1211 : fastSearch 0 11 [0, 6, 1, 3, 2, 5, 7, 4] = out1211 := by decide +kernel

def out1212 : List Schedule := []

theorem checked1212 : fastSearch 0 11 [0, 1, 6, 3, 5, 2, 7, 4] = out1212 := by decide +kernel

def out1213 : List Schedule := []

theorem checked1213 : fastSearch 0 11 [6, 1, 0, 3, 5, 2, 7, 4] = out1213 := by decide +kernel

theorem next1214 : fastNext 0 [0, 1, 6, 3, 2, 5, 4, 7] = [[[0], [1, 6], [3], [2, 5], [4], [7]], [[0], [1, 6], [3], [2], [5], [4, 7]], [[0], [1], [6], [3], [2, 5], [4, 7]], [[0, 1, 6], [3], [2, 5], [4, 7]]] := by decide +kernel

def out1215 : List Schedule := []

theorem checked1215 : fastSearch 0 12 [1, 0, 6, 3, 2, 5, 4, 7] = out1215 := by decide +kernel

def out1216 : List Schedule := []

theorem checked1216 : fastSearch 0 12 [6, 3, 2, 1, 0, 5, 4, 7] = out1216 := by decide +kernel

def out1217 : List Schedule := []

theorem checked1217 : fastSearch 0 11 [0, 2, 6, 3, 1, 5, 7, 4] = out1217 := by decide +kernel

def out1218 : List Schedule := []

theorem checked1218 : fastSearch 0 11 [2, 0, 6, 3, 1, 5, 7, 4] = out1218 := by decide +kernel

def out1219 : List Schedule := []

theorem checked1219 : fastSearch 0 11 [0, 2, 1, 6, 3, 7, 5, 4] = out1219 := by decide +kernel

end MarkedDeterminantCoverage0
