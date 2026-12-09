/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction14
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction14.checked280
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out280 : List Schedule := []

theorem checked280 : fastSearch 2 11 [2, 1, 0, 6, 4, 7, 3, 5] = out280 := by decide +kernel

def out281 : List Schedule := []

theorem checked281 : fastSearch 2 11 [1, 0, 6, 4, 2, 7, 3, 5] = out281 := by decide +kernel

def out282 : List Schedule := [[[[0, 6], [4], [2], [1, 7], [3], [5]], [[6], [0], [4], [2, 7], [1, 3, 5]], [[6], [0, 4, 7], [2, 5], [3], [1]], [[6, 7], [4], [0, 5], [2], [3], [1]], [[7], [6], [4], [5], [0, 2, 3], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

theorem checked282 : fastSearch 2 11 [0, 6, 4, 2, 1, 7, 3, 5] = out282 := by decide +kernel

def out283 : List Schedule := []

theorem checked283 : fastSearch 2 11 [6, 4, 2, 1, 0, 7, 3, 5] = out283 := by decide +kernel

theorem next284 : fastNext 2 [0, 1, 2, 4, 6, 3, 7, 5] = [[[0], [1, 2, 4], [6], [3], [7], [5]], [[0, 1], [2], [4, 6], [3], [7], [5]], [[0, 1, 2, 4, 6], [3], [7], [5]], [[0, 1], [2], [4], [6], [3, 7], [5]], [[0, 1, 2, 4], [6], [3, 7], [5]], [[0], [1], [2], [4, 6], [3, 7], [5]], [[0, 1, 2], [4, 6], [3, 7], [5]], [[0, 1], [2, 4, 6], [3, 7], [5]], [[0], [1, 2, 4, 6], [3, 7], [5]], [[0, 1, 2, 4, 6], [3, 7], [5]]] := by decide +kernel

def out285 : List Schedule := []

theorem checked285 : fastSearch 2 11 [2, 1, 6, 4, 0, 3, 7, 5] = out285 := by decide +kernel

def out286 : List Schedule := []

theorem checked286 : fastSearch 2 10 [2, 4, 1, 6, 0, 7, 3, 5] = out286 := by decide +kernel

def out287 : List Schedule := []

theorem checked287 : fastSearch 2 10 [2, 4, 1, 0, 7, 6, 3, 5] = out287 := by decide +kernel

def out288 : List Schedule := []

theorem checked288 : fastSearch 2 10 [2, 1, 4, 7, 6, 0, 3, 5] = out288 := by decide +kernel

def out289 : List Schedule := []

theorem checked289 : fastSearch 2 10 [2, 4, 1, 0, 6, 7, 5, 3] = out289 := by decide +kernel

def out290 : List Schedule := []

theorem checked290 : fastSearch 2 10 [2, 1, 4, 6, 0, 7, 5, 3] = out290 := by decide +kernel

def out291 : List Schedule := []

theorem checked291 : fastSearch 2 10 [2, 1, 4, 0, 7, 6, 5, 3] = out291 := by decide +kernel

def out292 : List Schedule := []

theorem checked292 : fastSearch 2 10 [2, 4, 1, 7, 6, 0, 5, 3] = out292 := by decide +kernel

theorem next293 : fastNext 2 [2, 1, 4, 0, 6, 7, 3, 5] = [[[2], [1, 4], [0, 6], [7], [3], [5]], [[2], [1, 4], [0], [6, 7], [3], [5]], [[2], [1], [4], [0, 6, 7], [3], [5]], [[2], [1, 4], [0], [6], [7], [3, 5]], [[2], [1], [4], [0, 6], [7], [3, 5]], [[2], [1], [4], [0], [6, 7], [3, 5]], [[2], [1, 4], [0, 6, 7], [3, 5]]] := by decide +kernel

theorem next294 : fastNext 2 [2, 1, 0, 4, 6, 3, 7, 5] = [[[2], [1], [0, 4, 6], [3], [7], [5]], [[2], [1], [0, 4], [6], [3, 7], [5]], [[2], [1], [0], [4, 6], [3, 7], [5]]] := by decide +kernel

def out295 : List Schedule := []

theorem checked295 : fastSearch 2 10 [1, 4, 6, 2, 0, 7, 3, 5] = out295 := by decide +kernel

def out296 : List Schedule := []

theorem checked296 : fastSearch 2 10 [4, 1, 0, 2, 7, 6, 3, 5] = out296 := by decide +kernel

def out297 : List Schedule := []

theorem checked297 : fastSearch 2 10 [4, 1, 7, 6, 2, 0, 3, 5] = out297 := by decide +kernel

def out298 : List Schedule := []

theorem checked298 : fastSearch 2 10 [4, 1, 0, 2, 6, 7, 5, 3] = out298 := by decide +kernel

def out299 : List Schedule := []

theorem checked299 : fastSearch 2 10 [4, 1, 6, 2, 0, 7, 5, 3] = out299 := by decide +kernel

end MarkedDeterminantCoverage2
