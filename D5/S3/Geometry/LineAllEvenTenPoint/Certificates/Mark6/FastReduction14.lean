/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction14
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction14.checked280
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out280 : List Schedule := []

theorem checked280 : fastSearch 6 9 [4, 2, 5, 0, 7, 6, 3, 1] = out280 := by decide +kernel

def out281 : List Schedule := []

theorem checked281 : fastSearch 6 9 [4, 2, 0, 7, 5, 6, 3, 1] = out281 := by decide +kernel

def out282 : List Schedule := []

theorem checked282 : fastSearch 6 9 [2, 4, 7, 5, 0, 6, 3, 1] = out282 := by decide +kernel

def out283 : List Schedule := []

theorem checked283 : fastSearch 6 9 [4, 2, 7, 5, 0, 6, 3, 1] = out283 := by decide +kernel

theorem next284 : fastNext 6 [2, 4, 0, 5, 7, 1, 3, 6] = [[[2, 4], [0, 5], [7], [1], [3], [6]], [[2, 4], [0], [5, 7], [1], [3], [6]], [[2], [4], [0, 5, 7], [1], [3], [6]], [[2, 4], [0], [5], [7], [1, 3], [6]], [[2], [4], [0, 5], [7], [1, 3], [6]], [[2], [4], [0], [5, 7], [1, 3], [6]], [[2, 4], [0, 5, 7], [1, 3], [6]], [[2], [4], [0, 5, 7], [1], [3, 6]], [[2, 4], [0, 5], [7], [1, 3, 6]], [[2, 4], [0], [5, 7], [1, 3, 6]], [[2], [4], [0, 5, 7], [1, 3, 6]], [[2, 4], [0, 5, 7], [1, 3, 6]]] := by decide +kernel

def out285 : List Schedule := []

theorem checked285 : fastSearch 6 10 [2, 0, 5, 4, 7, 1, 3, 6] = out285 := by decide +kernel

theorem next286 : fastNext 6 [2, 0, 4, 5, 1, 7, 3, 6] = [[[2], [0, 4, 5], [1], [7], [3], [6]], [[2], [0, 4], [5], [1, 7], [3], [6]], [[2], [0], [4, 5], [1, 7], [3], [6]], [[2], [0, 4, 5], [1], [7], [3, 6]]] := by decide +kernel

theorem next287 : fastNext 6 [2, 0, 4, 1, 5, 3, 7, 6] = [[[2], [0, 4], [1, 5], [3], [7], [6]], [[2], [0, 4], [1], [5], [3, 7], [6]], [[2], [0], [4], [1, 5], [3, 7], [6]]] := by decide +kernel

def out288 : List Schedule := []

theorem checked288 : fastSearch 6 12 [0, 2, 1, 4, 3, 7, 6, 5] = out288 := by decide +kernel

def out289 : List Schedule := []

theorem checked289 : fastSearch 6 12 [2, 0, 4, 1, 3, 7, 6, 5] = out289 := by decide +kernel

def out290 : List Schedule := []

theorem checked290 : fastSearch 6 12 [2, 0, 1, 4, 7, 6, 5, 3] = out290 := by decide +kernel

def out291 : List Schedule := []

theorem checked291 : fastSearch 6 12 [0, 2, 4, 1, 7, 6, 5, 3] = out291 := by decide +kernel

def out292 : List Schedule := []

theorem checked292 : fastSearch 6 12 [2, 0, 4, 1, 7, 6, 5, 3] = out292 := by decide +kernel

theorem next293 : fastNext 6 [0, 2, 1, 4, 3, 5, 6, 7] = [[[0, 2], [1, 4], [3], [5], [6], [7]], [[0, 2], [1], [4], [3, 5], [6], [7]], [[0], [2], [1, 4], [3, 5], [6], [7]], [[0, 2], [1, 4], [3, 5, 6], [7]], [[0, 2], [1, 4], [3, 5], [6, 7]], [[0], [2], [1], [4], [3], [5, 6, 7]], [[0, 2], [1, 4], [3], [5, 6, 7]], [[0, 2], [1], [4], [3, 5, 6, 7]], [[0], [2], [1, 4], [3, 5, 6, 7]], [[0, 2], [1, 4], [3, 5, 6, 7]]] := by decide +kernel

def out294 : List Schedule := []

theorem checked294 : fastSearch 6 12 [4, 1, 0, 3, 2, 5, 6, 7] = out294 := by decide +kernel

def out295 : List Schedule := []

theorem checked295 : fastSearch 6 11 [1, 4, 0, 5, 3, 2, 6, 7] = out295 := by decide +kernel

def out296 : List Schedule := []

theorem checked296 : fastSearch 6 11 [1, 0, 4, 3, 5, 7, 6, 2] = out296 := by decide +kernel

def out297 : List Schedule := []

theorem checked297 : fastSearch 6 11 [1, 4, 0, 5, 3, 7, 6, 2] = out297 := by decide +kernel

theorem next298 : fastNext 6 [1, 0, 4, 3, 5, 2, 6, 7] = [[[1], [0, 4], [3, 5], [2], [6], [7]], [[1], [0], [4], [3], [5], [2, 6, 7]], [[1], [0, 4], [3, 5], [2, 6, 7]]] := by decide +kernel

def out299 : List Schedule := []

theorem checked299 : fastSearch 6 11 [4, 0, 3, 1, 5, 2, 6, 7] = out299 := by decide +kernel

end MarkedDeterminantCoverage6
