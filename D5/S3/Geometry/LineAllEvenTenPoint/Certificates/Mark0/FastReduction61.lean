/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction61
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction61.next1220
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next1220 : fastNext 0 [0, 2, 1, 3, 6, 5, 7, 4] = [[[0], [2], [1, 3, 6], [5], [7], [4]], [[0, 2], [1, 3, 6], [5], [7], [4]], [[0], [2], [1, 3], [6], [5, 7], [4]], [[0], [2], [1], [3, 6], [5, 7], [4]]] := by decide +kernel

def out1221 : List Schedule := []

theorem checked1221 : fastSearch 0 11 [0, 3, 1, 6, 2, 5, 7, 4] = out1221 := by decide +kernel

def out1222 : List Schedule := []

theorem checked1222 : fastSearch 0 11 [0, 1, 3, 6, 2, 7, 5, 4] = out1222 := by decide +kernel

def out1223 : List Schedule := []

theorem checked1223 : fastSearch 0 11 [3, 1, 0, 6, 2, 7, 5, 4] = out1223 := by decide +kernel

theorem next1224 : fastNext 0 [0, 1, 3, 2, 6, 5, 7, 4] = [[[0], [1, 3], [2, 6], [5], [7], [4]], [[0], [1, 3], [2], [6], [5, 7], [4]], [[0], [1], [3], [2, 6], [5, 7], [4]], [[0, 1, 3], [2, 6], [5, 7], [4]]] := by decide +kernel

def out1225 : List Schedule := []

theorem checked1225 : fastSearch 0 12 [3, 2, 1, 0, 6, 5, 7, 4] = out1225 := by decide +kernel

def out1226 : List Schedule := []

theorem checked1226 : fastSearch 0 11 [0, 6, 2, 1, 3, 5, 7, 4] = out1226 := by decide +kernel

def out1227 : List Schedule := []

theorem checked1227 : fastSearch 0 10 [0, 6, 1, 5, 2, 3, 7, 4] = out1227 := by decide +kernel

def out1228 : List Schedule := []

theorem checked1228 : fastSearch 0 10 [0, 6, 1, 2, 5, 7, 3, 4] = out1228 := by decide +kernel

def out1229 : List Schedule := []

theorem checked1229 : fastSearch 0 10 [0, 1, 6, 5, 2, 7, 3, 4] = out1229 := by decide +kernel

def out1230 : List Schedule := []

theorem checked1230 : fastSearch 0 10 [6, 1, 0, 5, 2, 7, 3, 4] = out1230 := by decide +kernel

theorem next1231 : fastNext 0 [0, 1, 6, 2, 5, 3, 7, 4] = [[[0], [1, 6], [2, 5], [3], [7], [4]], [[0], [1, 6], [2], [5], [3, 7], [4]], [[0], [1], [6], [2, 5], [3, 7], [4]], [[0, 1, 6], [2, 5], [3, 7], [4]]] := by decide +kernel

def out1232 : List Schedule := []

theorem checked1232 : fastSearch 0 11 [6, 2, 1, 0, 5, 3, 7, 4] = out1232 := by decide +kernel

def out1233 : List Schedule := []

theorem checked1233 : fastSearch 0 11 [0, 1, 6, 2, 3, 7, 5, 4] = out1233 := by decide +kernel

def out1234 : List Schedule := []

theorem checked1234 : fastSearch 0 11 [6, 2, 1, 0, 3, 7, 5, 4] = out1234 := by decide +kernel

def out1235 : List Schedule := []

theorem checked1235 : fastSearch 0 11 [0, 1, 2, 6, 7, 5, 3, 4] = out1235 := by decide +kernel

def out1236 : List Schedule := []

theorem checked1236 : fastSearch 0 11 [1, 0, 2, 6, 7, 5, 3, 4] = out1236 := by decide +kernel

def out1237 : List Schedule := []

theorem checked1237 : fastSearch 0 11 [2, 1, 0, 6, 7, 5, 3, 4] = out1237 := by decide +kernel

def out1238 : List Schedule := []

theorem checked1238 : fastSearch 0 11 [0, 6, 2, 1, 7, 5, 3, 4] = out1238 := by decide +kernel

def out1239 : List Schedule := []

theorem checked1239 : fastSearch 0 11 [6, 2, 1, 0, 7, 5, 3, 4] = out1239 := by decide +kernel

end MarkedDeterminantCoverage0
