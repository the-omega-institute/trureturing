/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction14
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction14.checked280
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out280 : List Schedule := []

theorem checked280 : fastSearch 5 11 [0, 4, 1, 3, 6, 5, 7, 2] = out280 := by decide +kernel

def out281 : List Schedule := []

theorem checked281 : fastSearch 5 11 [0, 1, 4, 6, 3, 5, 7, 2] = out281 := by decide +kernel

def out282 : List Schedule := []

theorem checked282 : fastSearch 5 11 [4, 1, 0, 6, 3, 5, 7, 2] = out282 := by decide +kernel

theorem next283 : fastNext 5 [0, 1, 4, 3, 6, 5, 2, 7] = [[[0, 1, 4], [3], [6], [5], [2], [7]], [[0, 1], [4], [3, 6], [5], [2], [7]], [[0], [1, 4], [3, 6], [5], [2], [7]], [[0, 1], [4], [3], [6], [5], [2, 7]], [[0], [1, 4], [3], [6], [5], [2, 7]], [[0], [1], [4], [3, 6], [5], [2, 7]], [[0, 1, 4], [3, 6], [5], [2, 7]]] := by decide +kernel

def out284 : List Schedule := []

theorem checked284 : fastSearch 5 12 [4, 1, 0, 3, 6, 5, 2, 7] = out284 := by decide +kernel

def out285 : List Schedule := []

theorem checked285 : fastSearch 5 12 [1, 0, 4, 3, 2, 5, 7, 6] = out285 := by decide +kernel

def out286 : List Schedule := []

theorem checked286 : fastSearch 5 11 [4, 0, 3, 1, 2, 5, 7, 6] = out286 := by decide +kernel

def out287 : List Schedule := []

theorem checked287 : fastSearch 5 11 [0, 4, 1, 3, 7, 5, 2, 6] = out287 := by decide +kernel

def out288 : List Schedule := []

theorem checked288 : fastSearch 5 11 [4, 0, 3, 1, 7, 5, 2, 6] = out288 := by decide +kernel

theorem next289 : fastNext 5 [0, 4, 1, 3, 2, 5, 7, 6] = [[[0, 4], [1, 3], [2], [5], [7], [6]], [[0], [4], [1], [3], [2, 5, 7], [6]], [[0, 4], [1, 3], [2, 5, 7], [6]]] := by decide +kernel

def out290 : List Schedule := []

theorem checked290 : fastSearch 5 12 [4, 1, 0, 3, 2, 7, 6, 5] = out290 := by decide +kernel

def out291 : List Schedule := []

theorem checked291 : fastSearch 5 12 [1, 0, 4, 3, 7, 6, 5, 2] = out291 := by decide +kernel

def out292 : List Schedule := []

theorem checked292 : fastSearch 5 12 [0, 4, 1, 3, 7, 6, 5, 2] = out292 := by decide +kernel

def out293 : List Schedule := []

theorem checked293 : fastSearch 5 12 [4, 1, 0, 3, 7, 6, 5, 2] = out293 := by decide +kernel

theorem next294 : fastNext 5 [0, 1, 4, 3, 2, 5, 6, 7] = [[[0, 1, 4], [3], [2], [5], [6], [7]], [[0, 1, 4], [3], [2, 5], [6], [7]], [[0, 1, 4], [3], [2], [5, 6], [7]], [[0], [1], [4], [3], [2, 5, 6], [7]], [[0, 1, 4], [3], [2, 5, 6], [7]], [[0, 1], [4], [3], [2], [5], [6, 7]], [[0], [1, 4], [3], [2], [5], [6, 7]], [[0, 1, 4], [3], [2], [5, 6, 7]], [[0, 1], [4], [3], [2, 5, 6, 7]], [[0], [1, 4], [3], [2, 5, 6, 7]], [[0, 1, 4], [3], [2, 5, 6, 7]]] := by decide +kernel

def out295 : List Schedule := []

theorem checked295 : fastSearch 5 13 [4, 3, 2, 1, 0, 5, 6, 7] = out295 := by decide +kernel

def out296 : List Schedule := []

theorem checked296 : fastSearch 5 11 [2, 1, 3, 6, 5, 0, 4, 7] = out296 := by decide +kernel

def out297 : List Schedule := []

theorem checked297 : fastSearch 5 11 [2, 3, 1, 0, 5, 6, 7, 4] = out297 := by decide +kernel

def out298 : List Schedule := []

theorem checked298 : fastSearch 5 11 [2, 3, 1, 6, 5, 0, 7, 4] = out298 := by decide +kernel

theorem next299 : fastNext 5 [2, 1, 3, 0, 5, 6, 4, 7] = [[[2], [1], [3], [0, 5, 6], [4], [7]], [[2], [1, 3], [0], [5], [6], [4, 7]], [[2], [1, 3], [0, 5, 6], [4, 7]]] := by decide +kernel

end MarkedDeterminantCoverage5
