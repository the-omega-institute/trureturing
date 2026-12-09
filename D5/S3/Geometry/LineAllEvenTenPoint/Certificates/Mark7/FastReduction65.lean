/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction65
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction65.checked1300
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1300 : List Schedule := []

theorem checked1300 : fastSearch 7 9 [3, 1, 6, 4, 0, 7, 5, 2] = out1300 := by decide +kernel

def out1301 : List Schedule := []

theorem checked1301 : fastSearch 7 9 [1, 6, 3, 4, 0, 7, 5, 2] = out1301 := by decide +kernel

def out1302 : List Schedule := []

theorem checked1302 : fastSearch 7 9 [6, 3, 1, 4, 0, 7, 5, 2] = out1302 := by decide +kernel

theorem next1303 : fastNext 7 [1, 3, 6, 0, 4, 2, 5, 7] = [[[1, 3, 6], [0], [4], [2], [5], [7]], [[1, 3], [6], [0, 4], [2], [5], [7]], [[1], [3, 6], [0, 4], [2], [5], [7]], [[1, 3], [6], [0], [4], [2, 5], [7]], [[1], [3, 6], [0], [4], [2, 5], [7]], [[1], [3], [6], [0, 4], [2, 5], [7]], [[1, 3, 6], [0, 4], [2, 5], [7]], [[1, 3, 6], [0], [4], [2], [5, 7]], [[1, 3, 6], [0], [4], [2, 5, 7]], [[1, 3], [6], [0, 4], [2, 5, 7]], [[1], [3, 6], [0, 4], [2, 5, 7]], [[1, 3, 6], [0, 4], [2, 5, 7]]] := by decide +kernel

def out1304 : List Schedule := []

theorem checked1304 : fastSearch 7 10 [3, 1, 0, 6, 2, 5, 4, 7] = out1304 := by decide +kernel

def out1305 : List Schedule := []

theorem checked1305 : fastSearch 7 10 [1, 3, 6, 0, 2, 5, 4, 7] = out1305 := by decide +kernel

def out1306 : List Schedule := []

theorem checked1306 : fastSearch 7 10 [1, 3, 0, 6, 5, 4, 2, 7] = out1306 := by decide +kernel

def out1307 : List Schedule := []

theorem checked1307 : fastSearch 7 10 [3, 1, 6, 0, 5, 4, 2, 7] = out1307 := by decide +kernel

def out1308 : List Schedule := []

theorem checked1308 : fastSearch 7 10 [3, 1, 6, 0, 4, 2, 7, 5] = out1308 := by decide +kernel

def out1309 : List Schedule := []

theorem checked1309 : fastSearch 7 10 [3, 1, 6, 0, 2, 7, 5, 4] = out1309 := by decide +kernel

def out1310 : List Schedule := []

theorem checked1310 : fastSearch 7 10 [3, 1, 0, 6, 7, 5, 4, 2] = out1310 := by decide +kernel

def out1311 : List Schedule := []

theorem checked1311 : fastSearch 7 10 [1, 3, 6, 0, 7, 5, 4, 2] = out1311 := by decide +kernel

def out1312 : List Schedule := []

theorem checked1312 : fastSearch 7 10 [3, 1, 6, 0, 7, 5, 4, 2] = out1312 := by decide +kernel

theorem next1313 : fastNext 7 [1, 3, 0, 6, 2, 4, 5, 7] = [[[1, 3], [0, 6], [2], [4], [5], [7]], [[1, 3], [0], [6], [2, 4], [5], [7]], [[1], [3], [0, 6], [2, 4], [5], [7]], [[1, 3], [0], [6], [2], [4, 5], [7]], [[1], [3], [0, 6], [2], [4, 5], [7]], [[1], [3], [0], [6], [2, 4, 5], [7]], [[1, 3], [0, 6], [2, 4, 5], [7]], [[1, 3], [0, 6], [2, 4], [5, 7]], [[1, 3], [0, 6], [2], [4, 5, 7]], [[1, 3], [0], [6], [2, 4, 5, 7]], [[1], [3], [0, 6], [2, 4, 5, 7]], [[1, 3], [0, 6], [2, 4, 5, 7]]] := by decide +kernel

def out1314 : List Schedule := []

theorem checked1314 : fastSearch 7 10 [1, 6, 3, 0, 2, 5, 4, 7] = out1314 := by decide +kernel

def out1315 : List Schedule := []

theorem checked1315 : fastSearch 7 10 [1, 0, 6, 3, 5, 2, 4, 7] = out1315 := by decide +kernel

def out1316 : List Schedule := []

theorem checked1316 : fastSearch 7 10 [1, 6, 3, 0, 2, 5, 7, 4] = out1316 := by decide +kernel

theorem next1317 : fastNext 7 [1, 0, 3, 6, 2, 5, 4, 7] = [[[1], [0, 3, 6], [2], [5], [4], [7]], [[1], [0, 3], [6], [2, 5], [4], [7]], [[1], [0], [3, 6], [2, 5], [4], [7]], [[1], [0, 3, 6], [2], [5], [4, 7]]] := by decide +kernel

def out1318 : List Schedule := []

theorem checked1318 : fastSearch 7 11 [1, 3, 0, 6, 2, 7, 5, 4] = out1318 := by decide +kernel

theorem next1319 : fastNext 7 [1, 0, 3, 2, 6, 4, 5, 7] = [[[1], [0, 3], [2, 6], [4], [5], [7]], [[1], [0, 3], [2], [6], [4, 5], [7]], [[1], [0], [3], [2, 6], [4, 5], [7]], [[1], [0, 3], [2, 6], [4, 5, 7]]] := by decide +kernel

end MarkedDeterminantCoverage7
