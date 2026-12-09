/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction14
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction14.checked280
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out280 : List Schedule := []

theorem checked280 : fastSearch 1 10 [6, 4, 1, 0, 2, 7, 3, 5] = out280 := by decide +kernel

def out281 : List Schedule := []

theorem checked281 : fastSearch 1 10 [0, 1, 4, 6, 7, 3, 2, 5] = out281 := by decide +kernel

def out282 : List Schedule := []

theorem checked282 : fastSearch 1 10 [1, 0, 4, 6, 7, 3, 2, 5] = out282 := by decide +kernel

def out283 : List Schedule := []

theorem checked283 : fastSearch 1 10 [0, 4, 1, 6, 7, 3, 2, 5] = out283 := by decide +kernel

def out284 : List Schedule := []

theorem checked284 : fastSearch 1 10 [4, 1, 0, 6, 7, 3, 2, 5] = out284 := by decide +kernel

def out285 : List Schedule := []

theorem checked285 : fastSearch 1 10 [0, 6, 4, 1, 7, 3, 2, 5] = out285 := by decide +kernel

def out286 : List Schedule := []

theorem checked286 : fastSearch 1 10 [6, 4, 1, 0, 7, 3, 2, 5] = out286 := by decide +kernel

theorem next287 : fastNext 1 [0, 1, 4, 6, 2, 3, 7, 5] = [[[0, 1, 4], [6], [2], [3], [7], [5]], [[0], [1], [4, 6], [2, 3], [7], [5]], [[0, 1, 4, 6], [2, 3], [7], [5]], [[0], [1], [4, 6], [2], [3, 7], [5]], [[0, 1, 4, 6], [2], [3, 7], [5]], [[0], [1], [4], [6], [2, 3, 7], [5]], [[0, 1], [4], [6], [2, 3, 7], [5]], [[0], [1, 4], [6], [2, 3, 7], [5]], [[0, 1, 4], [6], [2, 3, 7], [5]], [[0], [1, 4, 6], [2, 3, 7], [5]], [[0, 1, 4, 6], [2, 3, 7], [5]]] := by decide +kernel

def out288 : List Schedule := []

theorem checked288 : fastSearch 1 11 [4, 1, 0, 6, 2, 3, 7, 5] = out288 := by decide +kernel

def out289 : List Schedule := []

theorem checked289 : fastSearch 1 11 [0, 1, 4, 2, 6, 7, 5, 3] = out289 := by decide +kernel

def out290 : List Schedule := []

theorem checked290 : fastSearch 1 11 [1, 0, 4, 2, 6, 7, 5, 3] = out290 := by decide +kernel

def out291 : List Schedule := []

theorem checked291 : fastSearch 1 11 [0, 4, 1, 2, 6, 7, 5, 3] = out291 := by decide +kernel

def out292 : List Schedule := []

theorem checked292 : fastSearch 1 11 [4, 1, 0, 2, 6, 7, 5, 3] = out292 := by decide +kernel

def out293 : List Schedule := []

theorem checked293 : fastSearch 1 11 [4, 1, 0, 6, 2, 7, 5, 3] = out293 := by decide +kernel

theorem next294 : fastNext 1 [0, 1, 4, 2, 6, 3, 5, 7] = [[[0, 1, 4], [2], [6], [3], [5], [7]], [[0], [1], [4], [2, 6], [3, 5], [7]], [[0, 1, 4], [2, 6], [3, 5], [7]], [[0], [1], [4], [2, 6], [3], [5, 7]], [[0, 1, 4], [2, 6], [3], [5, 7]], [[0], [1], [4], [2], [6], [3, 5, 7]], [[0, 1], [4], [2], [6], [3, 5, 7]], [[0], [1, 4], [2], [6], [3, 5, 7]], [[0, 1, 4], [2], [6], [3, 5, 7]], [[0, 1, 4], [2, 6], [3, 5, 7]]] := by decide +kernel

def out295 : List Schedule := []

theorem checked295 : fastSearch 1 12 [4, 2, 1, 0, 6, 3, 5, 7] = out295 := by decide +kernel

def out296 : List Schedule := []

theorem checked296 : fastSearch 1 11 [4, 1, 0, 2, 3, 6, 7, 5] = out296 := by decide +kernel

def out297 : List Schedule := []

theorem checked297 : fastSearch 1 11 [0, 1, 4, 6, 3, 2, 7, 5] = out297 := by decide +kernel

def out298 : List Schedule := []

theorem checked298 : fastSearch 1 11 [1, 0, 4, 6, 3, 2, 7, 5] = out298 := by decide +kernel

def out299 : List Schedule := []

theorem checked299 : fastSearch 1 11 [0, 4, 1, 6, 3, 2, 7, 5] = out299 := by decide +kernel

end MarkedDeterminantCoverage1
