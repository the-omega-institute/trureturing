/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction13
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction13.checked260
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out260 : List Schedule := []

theorem checked260 : fastSearch 6 10 [4, 2, 5, 0, 7, 3, 1, 6] = out260 := by decide +kernel

theorem next261 : fastNext 6 [2, 4, 0, 5, 1, 3, 7, 6] = [[[2, 4], [0, 5], [1], [3], [7], [6]], [[2, 4], [0], [5], [1, 3], [7], [6]], [[2], [4], [0, 5], [1, 3], [7], [6]], [[2, 4], [0], [5], [1], [3, 7], [6]], [[2], [4], [0, 5], [1], [3, 7], [6]], [[2], [4], [0], [5], [1, 3, 7], [6]], [[2, 4], [0, 5], [1, 3, 7], [6]]] := by decide +kernel

def out262 : List Schedule := []

theorem checked262 : fastSearch 6 10 [4, 2, 1, 0, 5, 7, 3, 6] = out262 := by decide +kernel

def out263 : List Schedule := []

theorem checked263 : fastSearch 6 10 [2, 4, 5, 1, 0, 7, 3, 6] = out263 := by decide +kernel

def out264 : List Schedule := []

theorem checked264 : fastSearch 6 10 [4, 2, 0, 1, 7, 5, 3, 6] = out264 := by decide +kernel

def out265 : List Schedule := []

theorem checked265 : fastSearch 6 10 [2, 4, 1, 0, 7, 5, 3, 6] = out265 := by decide +kernel

def out266 : List Schedule := []

theorem checked266 : fastSearch 6 10 [2, 4, 0, 7, 5, 1, 3, 6] = out266 := by decide +kernel

def out267 : List Schedule := []

theorem checked267 : fastSearch 6 10 [4, 2, 1, 0, 7, 5, 6, 3] = out267 := by decide +kernel

def out268 : List Schedule := []

theorem checked268 : fastSearch 6 10 [2, 4, 0, 7, 5, 1, 6, 3] = out268 := by decide +kernel

def out269 : List Schedule := []

theorem checked269 : fastSearch 6 10 [2, 4, 7, 5, 1, 0, 6, 3] = out269 := by decide +kernel

def out270 : List Schedule := []

theorem checked270 : fastSearch 6 10 [4, 2, 7, 5, 1, 0, 6, 3] = out270 := by decide +kernel

theorem next271 : fastNext 6 [2, 4, 0, 1, 5, 7, 3, 6] = [[[2, 4], [0, 1], [5], [7], [3], [6]], [[2, 4], [0], [1, 5], [7], [3], [6]], [[2], [4], [0, 1, 5], [7], [3], [6]], [[2, 4], [0], [1], [5, 7], [3], [6]], [[2], [4], [0, 1], [5, 7], [3], [6]], [[2], [4], [0], [1, 5, 7], [3], [6]], [[2], [4], [0, 1, 5], [7], [3, 6]], [[2, 4], [0, 1], [5, 7], [3, 6]], [[2], [4], [0], [1, 5, 7], [3, 6]], [[2], [4], [0, 1, 5, 7], [3, 6]], [[2, 4], [0, 1, 5, 7], [3, 6]]] := by decide +kernel

def out272 : List Schedule := []

theorem checked272 : fastSearch 6 10 [2, 5, 4, 0, 1, 7, 3, 6] = out272 := by decide +kernel

def out273 : List Schedule := []

theorem checked273 : fastSearch 6 9 [4, 2, 0, 7, 5, 1, 3, 6] = out273 := by decide +kernel

def out274 : List Schedule := []

theorem checked274 : fastSearch 6 9 [2, 4, 7, 5, 0, 1, 3, 6] = out274 := by decide +kernel

def out275 : List Schedule := []

theorem checked275 : fastSearch 6 9 [4, 2, 0, 5, 7, 3, 1, 6] = out275 := by decide +kernel

def out276 : List Schedule := []

theorem checked276 : fastSearch 6 9 [2, 4, 5, 0, 7, 3, 1, 6] = out276 := by decide +kernel

def out277 : List Schedule := []

theorem checked277 : fastSearch 6 9 [2, 4, 0, 7, 5, 3, 1, 6] = out277 := by decide +kernel

def out278 : List Schedule := []

theorem checked278 : fastSearch 6 9 [4, 2, 7, 5, 0, 3, 1, 6] = out278 := by decide +kernel

def out279 : List Schedule := []

theorem checked279 : fastSearch 6 9 [2, 4, 7, 5, 0, 1, 6, 3] = out279 := by decide +kernel

end MarkedDeterminantCoverage6
