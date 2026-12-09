/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction13
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction13.checked260
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out260 : List Schedule := []

theorem checked260 : fastSearch 2 11 [1, 4, 2, 0, 6, 7, 5, 3] = out260 := by decide +kernel

def out261 : List Schedule := []

theorem checked261 : fastSearch 2 11 [1, 0, 6, 4, 2, 7, 5, 3] = out261 := by decide +kernel

def out262 : List Schedule := []

theorem checked262 : fastSearch 2 11 [1, 6, 4, 2, 0, 7, 5, 3] = out262 := by decide +kernel

theorem next263 : fastNext 2 [1, 0, 2, 4, 6, 3, 5, 7] = [[[1], [0, 2, 4], [6], [3], [5], [7]], [[1], [0], [2], [4, 6], [3, 5], [7]], [[1], [0, 2, 4, 6], [3, 5], [7]], [[1], [0], [2], [4, 6], [3], [5, 7]], [[1], [0, 2, 4, 6], [3], [5, 7]], [[1], [0], [2], [4], [6], [3, 5, 7]], [[1], [0, 2], [4], [6], [3, 5, 7]], [[1], [0], [2, 4], [6], [3, 5, 7]], [[1], [0, 2, 4], [6], [3, 5, 7]], [[1], [0], [2, 4, 6], [3, 5, 7]], [[1], [0, 2, 4, 6], [3, 5, 7]]] := by decide +kernel

def out264 : List Schedule := []

theorem checked264 : fastSearch 2 12 [4, 2, 1, 0, 6, 3, 5, 7] = out264 := by decide +kernel

def out265 : List Schedule := []

theorem checked265 : fastSearch 2 12 [4, 2, 1, 0, 3, 6, 7, 5] = out265 := by decide +kernel

def out266 : List Schedule := []

theorem checked266 : fastSearch 2 11 [6, 4, 2, 1, 0, 3, 7, 5] = out266 := by decide +kernel

def out267 : List Schedule := []

theorem checked267 : fastSearch 2 11 [1, 0, 2, 4, 6, 7, 3, 5] = out267 := by decide +kernel

def out268 : List Schedule := []

theorem checked268 : fastSearch 2 11 [4, 2, 1, 0, 6, 7, 3, 5] = out268 := by decide +kernel

def out269 : List Schedule := []

theorem checked269 : fastSearch 2 10 [0, 6, 2, 1, 4, 7, 3, 5] = out269 := by decide +kernel

def out270 : List Schedule := []

theorem checked270 : fastSearch 2 10 [1, 0, 2, 6, 7, 4, 3, 5] = out270 := by decide +kernel

def out271 : List Schedule := []

theorem checked271 : fastSearch 2 10 [6, 2, 1, 0, 7, 4, 3, 5] = out271 := by decide +kernel

def out272 : List Schedule := []

theorem checked272 : fastSearch 2 10 [1, 0, 2, 6, 4, 7, 5, 3] = out272 := by decide +kernel

def out273 : List Schedule := []

theorem checked273 : fastSearch 2 10 [6, 2, 1, 0, 4, 7, 5, 3] = out273 := by decide +kernel

def out274 : List Schedule := []

theorem checked274 : fastSearch 2 10 [0, 1, 2, 6, 7, 4, 5, 3] = out274 := by decide +kernel

def out275 : List Schedule := []

theorem checked275 : fastSearch 2 10 [2, 1, 0, 6, 7, 4, 5, 3] = out275 := by decide +kernel

def out276 : List Schedule := []

theorem checked276 : fastSearch 2 10 [1, 0, 6, 2, 7, 4, 5, 3] = out276 := by decide +kernel

def out277 : List Schedule := []

theorem checked277 : fastSearch 2 10 [0, 6, 2, 1, 7, 4, 5, 3] = out277 := by decide +kernel

def out278 : List Schedule := []

theorem checked278 : fastSearch 2 10 [6, 2, 1, 0, 7, 4, 5, 3] = out278 := by decide +kernel

theorem next279 : fastNext 2 [0, 1, 2, 6, 4, 7, 3, 5] = [[[0], [1, 2, 6], [4], [7], [3], [5]], [[0, 1], [2], [6], [4, 7], [3], [5]], [[0, 1, 2, 6], [4, 7], [3], [5]], [[0, 1], [2], [6], [4], [7], [3, 5]], [[0, 1, 2, 6], [4], [7], [3, 5]], [[0], [1], [2], [6], [4, 7], [3, 5]], [[0, 1, 2], [6], [4, 7], [3, 5]], [[0, 1], [2, 6], [4, 7], [3, 5]], [[0], [1, 2, 6], [4, 7], [3, 5]], [[0, 1, 2, 6], [4, 7], [3, 5]]] := by decide +kernel

end MarkedDeterminantCoverage2
