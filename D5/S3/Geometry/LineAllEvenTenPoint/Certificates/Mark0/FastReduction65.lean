/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction65
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction65.checked1300
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1300 : List Schedule := []

theorem checked1300 : fastSearch 0 9 [0, 4, 2, 7, 1, 6, 5, 3] = out1300 := by decide +kernel

def out1301 : List Schedule := []

theorem checked1301 : fastSearch 0 9 [4, 0, 2, 7, 1, 6, 5, 3] = out1301 := by decide +kernel

def out1302 : List Schedule := []

theorem checked1302 : fastSearch 0 9 [4, 0, 2, 7, 6, 5, 3, 1] = out1302 := by decide +kernel

def out1303 : List Schedule := []

theorem checked1303 : fastSearch 0 9 [4, 0, 7, 2, 6, 5, 3, 1] = out1303 := by decide +kernel

theorem next1304 : fastNext 0 [0, 4, 2, 7, 1, 3, 5, 6] = [[[0], [4], [2, 7], [1, 3], [5], [6]], [[0], [4], [2, 7], [1], [3, 5], [6]], [[0], [4], [2], [7], [1, 3, 5], [6]], [[0, 4], [2], [7], [1, 3, 5], [6]], [[0], [4], [2, 7], [1], [3], [5, 6]], [[0], [4], [2], [7], [1, 3], [5, 6]], [[0, 4], [2, 7], [1, 3], [5, 6]], [[0], [4], [2], [7], [1], [3, 5, 6]], [[0, 4], [2], [7], [1], [3, 5, 6]], [[0, 4], [2], [7], [1, 3, 5, 6]], [[0, 4], [2, 7], [1, 3, 5, 6]]] := by decide +kernel

def out1305 : List Schedule := []

theorem checked1305 : fastSearch 0 9 [0, 7, 4, 2, 1, 5, 3, 6] = out1305 := by decide +kernel

def out1306 : List Schedule := []

theorem checked1306 : fastSearch 0 9 [0, 4, 2, 7, 5, 1, 3, 6] = out1306 := by decide +kernel

def out1307 : List Schedule := []

theorem checked1307 : fastSearch 0 9 [0, 2, 7, 4, 5, 1, 3, 6] = out1307 := by decide +kernel

def out1308 : List Schedule := []

theorem checked1308 : fastSearch 0 9 [7, 4, 2, 0, 5, 1, 3, 6] = out1308 := by decide +kernel

def out1309 : List Schedule := []

theorem checked1309 : fastSearch 0 9 [0, 4, 2, 7, 1, 5, 6, 3] = out1309 := by decide +kernel

def out1310 : List Schedule := []

theorem checked1310 : fastSearch 0 9 [0, 2, 7, 4, 1, 5, 6, 3] = out1310 := by decide +kernel

def out1311 : List Schedule := []

theorem checked1311 : fastSearch 0 9 [7, 4, 2, 0, 1, 5, 6, 3] = out1311 := by decide +kernel

def out1312 : List Schedule := []

theorem checked1312 : fastSearch 0 9 [0, 2, 4, 7, 5, 1, 6, 3] = out1312 := by decide +kernel

def out1313 : List Schedule := []

theorem checked1313 : fastSearch 0 9 [4, 2, 0, 7, 5, 1, 6, 3] = out1313 := by decide +kernel

def out1314 : List Schedule := []

theorem checked1314 : fastSearch 0 9 [2, 0, 7, 4, 5, 1, 6, 3] = out1314 := by decide +kernel

def out1315 : List Schedule := []

theorem checked1315 : fastSearch 0 9 [0, 7, 4, 2, 5, 1, 6, 3] = out1315 := by decide +kernel

def out1316 : List Schedule := []

theorem checked1316 : fastSearch 0 9 [7, 4, 2, 0, 5, 1, 6, 3] = out1316 := by decide +kernel

theorem next1317 : fastNext 0 [0, 2, 4, 7, 1, 5, 3, 6] = [[[0], [2, 4, 7], [1], [5], [3], [6]], [[0], [2, 4], [7], [1, 5], [3], [6]], [[0], [2], [4, 7], [1, 5], [3], [6]], [[0, 2, 4, 7], [1, 5], [3], [6]], [[0], [2, 4], [7], [1], [5], [3, 6]], [[0], [2], [4, 7], [1], [5], [3, 6]], [[0, 2, 4, 7], [1], [5], [3, 6]], [[0], [2], [4], [7], [1, 5], [3, 6]], [[0, 2, 4], [7], [1, 5], [3, 6]], [[0, 2], [4, 7], [1, 5], [3, 6]], [[0], [2, 4, 7], [1, 5], [3, 6]], [[0, 2, 4, 7], [1, 5], [3, 6]]] := by decide +kernel

def out1318 : List Schedule := []

theorem checked1318 : fastSearch 0 10 [4, 2, 0, 7, 1, 5, 3, 6] = out1318 := by decide +kernel

def out1319 : List Schedule := []

theorem checked1319 : fastSearch 0 10 [0, 4, 2, 1, 7, 3, 6, 5] = out1319 := by decide +kernel

end MarkedDeterminantCoverage0
