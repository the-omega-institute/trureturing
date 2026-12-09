/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction14
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction14.checked280
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out280 : List Schedule := []

theorem checked280 : fastSearch 0 11 [2, 0, 5, 3, 1, 7, 6, 4] = out280 := by decide +kernel

def out281 : List Schedule := []

theorem checked281 : fastSearch 0 11 [5, 2, 0, 3, 1, 7, 6, 4] = out281 := by decide +kernel

def out282 : List Schedule := []

theorem checked282 : fastSearch 0 11 [2, 0, 5, 3, 7, 6, 4, 1] = out282 := by decide +kernel

def out283 : List Schedule := []

theorem checked283 : fastSearch 0 11 [5, 2, 0, 3, 7, 6, 4, 1] = out283 := by decide +kernel

theorem next284 : fastNext 0 [0, 2, 5, 3, 1, 4, 6, 7] = [[[0], [2, 5], [3], [1, 4], [6], [7]], [[0], [2, 5], [3], [1], [4, 6], [7]], [[0], [2], [5], [3], [1, 4, 6], [7]], [[0, 2], [5], [3], [1, 4, 6], [7]], [[0, 2, 5], [3], [1, 4, 6], [7]], [[0], [2, 5], [3], [1], [4], [6, 7]], [[0], [2], [5], [3], [1, 4], [6, 7]], [[0, 2, 5], [3], [1, 4], [6, 7]], [[0], [2], [5], [3], [1], [4, 6, 7]], [[0, 2], [5], [3], [1], [4, 6, 7]], [[0, 2, 5], [3], [1], [4, 6, 7]], [[0, 2], [5], [3], [1, 4, 6, 7]], [[0, 2, 5], [3], [1, 4, 6, 7]]] := by decide +kernel

def out285 : List Schedule := []

theorem checked285 : fastSearch 0 12 [2, 0, 5, 3, 1, 4, 6, 7] = out285 := by decide +kernel

def out286 : List Schedule := []

theorem checked286 : fastSearch 0 10 [0, 3, 5, 2, 6, 1, 4, 7] = out286 := by decide +kernel

def out287 : List Schedule := []

theorem checked287 : fastSearch 0 10 [0, 3, 5, 2, 1, 6, 7, 4] = out287 := by decide +kernel

def out288 : List Schedule := []

theorem checked288 : fastSearch 0 10 [0, 3, 2, 5, 6, 1, 7, 4] = out288 := by decide +kernel

def out289 : List Schedule := []

theorem checked289 : fastSearch 0 10 [3, 0, 5, 2, 6, 1, 7, 4] = out289 := by decide +kernel

theorem next290 : fastNext 0 [0, 3, 2, 5, 1, 6, 4, 7] = [[[0], [3], [2, 5], [1, 6], [4], [7]], [[0], [3], [2, 5], [1], [6], [4, 7]], [[0], [3], [2], [5], [1, 6], [4, 7]], [[0, 3], [2, 5], [1, 6], [4, 7]]] := by decide +kernel

def out291 : List Schedule := []

theorem checked291 : fastSearch 0 11 [0, 3, 2, 1, 6, 5, 4, 7] = out291 := by decide +kernel

def out292 : List Schedule := []

theorem checked292 : fastSearch 0 10 [0, 6, 3, 2, 5, 1, 4, 7] = out292 := by decide +kernel

def out293 : List Schedule := []

theorem checked293 : fastSearch 0 10 [0, 3, 2, 6, 5, 4, 1, 7] = out293 := by decide +kernel

def out294 : List Schedule := []

theorem checked294 : fastSearch 0 10 [0, 2, 6, 3, 5, 4, 1, 7] = out294 := by decide +kernel

def out295 : List Schedule := []

theorem checked295 : fastSearch 0 10 [6, 3, 2, 0, 5, 4, 1, 7] = out295 := by decide +kernel

def out296 : List Schedule := []

theorem checked296 : fastSearch 0 10 [0, 3, 2, 6, 5, 1, 7, 4] = out296 := by decide +kernel

def out297 : List Schedule := []

theorem checked297 : fastSearch 0 10 [0, 2, 6, 3, 5, 1, 7, 4] = out297 := by decide +kernel

def out298 : List Schedule := []

theorem checked298 : fastSearch 0 10 [6, 3, 2, 0, 5, 1, 7, 4] = out298 := by decide +kernel

def out299 : List Schedule := []

theorem checked299 : fastSearch 0 10 [0, 2, 3, 6, 5, 7, 4, 1] = out299 := by decide +kernel

end MarkedDeterminantCoverage0
