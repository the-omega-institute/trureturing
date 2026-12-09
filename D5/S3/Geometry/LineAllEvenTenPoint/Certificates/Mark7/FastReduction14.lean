/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction14
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction14.checked280
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out280 : List Schedule := []

theorem checked280 : fastSearch 7 11 [1, 4, 2, 5, 3, 0, 7, 6] = out280 := by decide +kernel

def out281 : List Schedule := []

theorem checked281 : fastSearch 7 11 [4, 1, 2, 3, 0, 7, 6, 5] = out281 := by decide +kernel

def out282 : List Schedule := []

theorem checked282 : fastSearch 7 11 [4, 1, 2, 0, 7, 6, 5, 3] = out282 := by decide +kernel

def out283 : List Schedule := []

theorem checked283 : fastSearch 7 11 [1, 4, 2, 7, 6, 5, 3, 0] = out283 := by decide +kernel

def out284 : List Schedule := []

theorem checked284 : fastSearch 7 11 [4, 1, 2, 7, 6, 5, 3, 0] = out284 := by decide +kernel

theorem next285 : fastNext 7 [1, 4, 2, 0, 3, 5, 6, 7] = [[[1, 4], [2], [0, 3], [5], [6], [7]], [[1, 4], [2], [0], [3, 5], [6], [7]], [[1], [4], [2], [0, 3, 5], [6], [7]], [[1, 4], [2], [0], [3], [5, 6], [7]], [[1], [4], [2], [0, 3], [5, 6], [7]], [[1], [4], [2], [0], [3, 5, 6], [7]], [[1], [4], [2], [0, 3, 5], [6, 7]], [[1, 4], [2], [0, 3], [5, 6, 7]], [[1, 4], [2], [0], [3, 5, 6, 7]], [[1], [4], [2], [0, 3, 5, 6, 7]], [[1, 4], [2], [0, 3, 5, 6, 7]]] := by decide +kernel

def out286 : List Schedule := []

theorem checked286 : fastSearch 7 9 [4, 2, 5, 1, 0, 3, 6, 7] = out286 := by decide +kernel

def out287 : List Schedule := []

theorem checked287 : fastSearch 7 9 [4, 2, 1, 5, 3, 0, 6, 7] = out287 := by decide +kernel

def out288 : List Schedule := []

theorem checked288 : fastSearch 7 9 [2, 4, 5, 1, 3, 0, 6, 7] = out288 := by decide +kernel

def out289 : List Schedule := []

theorem checked289 : fastSearch 7 9 [4, 2, 1, 5, 0, 6, 3, 7] = out289 := by decide +kernel

def out290 : List Schedule := []

theorem checked290 : fastSearch 7 9 [2, 4, 5, 1, 0, 6, 3, 7] = out290 := by decide +kernel

def out291 : List Schedule := []

theorem checked291 : fastSearch 7 9 [2, 4, 1, 5, 6, 3, 0, 7] = out291 := by decide +kernel

def out292 : List Schedule := []

theorem checked292 : fastSearch 7 9 [4, 2, 5, 1, 6, 3, 0, 7] = out292 := by decide +kernel

def out293 : List Schedule := []

theorem checked293 : fastSearch 7 9 [4, 2, 5, 1, 3, 0, 7, 6] = out293 := by decide +kernel

def out294 : List Schedule := []

theorem checked294 : fastSearch 7 9 [4, 2, 5, 1, 0, 7, 6, 3] = out294 := by decide +kernel

def out295 : List Schedule := []

theorem checked295 : fastSearch 7 9 [4, 2, 1, 5, 7, 6, 3, 0] = out295 := by decide +kernel

def out296 : List Schedule := []

theorem checked296 : fastSearch 7 9 [2, 4, 5, 1, 7, 6, 3, 0] = out296 := by decide +kernel

def out297 : List Schedule := []

theorem checked297 : fastSearch 7 9 [4, 2, 5, 1, 7, 6, 3, 0] = out297 := by decide +kernel

theorem next298 : fastNext 7 [2, 4, 1, 5, 0, 3, 6, 7] = [[[2, 4], [1, 5], [0], [3], [6], [7]], [[2, 4], [1], [5], [0, 3], [6], [7]], [[2], [4], [1, 5], [0, 3], [6], [7]], [[2, 4], [1], [5], [0], [3, 6], [7]], [[2], [4], [1, 5], [0], [3, 6], [7]], [[2], [4], [1], [5], [0, 3, 6], [7]], [[2, 4], [1, 5], [0, 3, 6], [7]], [[2, 4], [1, 5], [0, 3], [6, 7]], [[2, 4], [1, 5], [0], [3, 6, 7]], [[2, 4], [1], [5], [0, 3, 6, 7]], [[2], [4], [1, 5], [0, 3, 6, 7]], [[2, 4], [1, 5], [0, 3, 6, 7]]] := by decide +kernel

def out299 : List Schedule := []

theorem checked299 : fastSearch 7 10 [2, 4, 1, 0, 5, 6, 3, 7] = out299 := by decide +kernel

end MarkedDeterminantCoverage7
