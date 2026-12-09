/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction13
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction13.checked260
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out260 : List Schedule := []

theorem checked260 : fastSearch 0 11 [4, 1, 0, 5, 3, 7, 2, 6] = out260 := by decide +kernel

theorem next261 : fastNext 0 [0, 1, 4, 3, 5, 2, 7, 6] = [[[0], [1, 4], [3, 5], [2], [7], [6]], [[0], [1, 4], [3], [5], [2, 7], [6]], [[0], [1], [4], [3, 5], [2, 7], [6]], [[0, 1, 4], [3, 5], [2, 7], [6]]] := by decide +kernel

def out262 : List Schedule := []

theorem checked262 : fastSearch 0 12 [4, 1, 0, 3, 5, 2, 7, 6] = out262 := by decide +kernel

def out263 : List Schedule := []

theorem checked263 : fastSearch 0 12 [0, 1, 4, 3, 2, 7, 6, 5] = out263 := by decide +kernel

def out264 : List Schedule := []

theorem checked264 : fastSearch 0 12 [1, 0, 4, 3, 2, 7, 6, 5] = out264 := by decide +kernel

def out265 : List Schedule := []

theorem checked265 : fastSearch 0 12 [4, 1, 0, 3, 2, 7, 6, 5] = out265 := by decide +kernel

def out266 : List Schedule := []

theorem checked266 : fastSearch 0 12 [1, 0, 4, 3, 7, 6, 5, 2] = out266 := by decide +kernel

def out267 : List Schedule := []

theorem checked267 : fastSearch 0 12 [4, 1, 0, 3, 7, 6, 5, 2] = out267 := by decide +kernel

theorem next268 : fastNext 0 [0, 1, 4, 3, 2, 5, 6, 7] = [[[0], [1, 4], [3], [2, 5], [6], [7]], [[0], [1, 4], [3], [2], [5, 6], [7]], [[0], [1], [4], [3], [2, 5, 6], [7]], [[0, 1], [4], [3], [2, 5, 6], [7]], [[0, 1, 4], [3], [2, 5, 6], [7]], [[0], [1, 4], [3], [2], [5], [6, 7]], [[0], [1], [4], [3], [2, 5], [6, 7]], [[0, 1, 4], [3], [2, 5], [6, 7]], [[0], [1], [4], [3], [2], [5, 6, 7]], [[0, 1], [4], [3], [2], [5, 6, 7]], [[0, 1, 4], [3], [2], [5, 6, 7]], [[0, 1], [4], [3], [2, 5, 6, 7]], [[0, 1, 4], [3], [2, 5, 6, 7]]] := by decide +kernel

def out269 : List Schedule := []

theorem checked269 : fastSearch 0 13 [1, 0, 4, 3, 2, 5, 6, 7] = out269 := by decide +kernel

def out270 : List Schedule := []

theorem checked270 : fastSearch 0 13 [4, 3, 2, 1, 0, 5, 6, 7] = out270 := by decide +kernel

def out271 : List Schedule := []

theorem checked271 : fastSearch 0 11 [0, 5, 2, 3, 4, 1, 6, 7] = out271 := by decide +kernel

def out272 : List Schedule := []

theorem checked272 : fastSearch 0 11 [0, 5, 2, 3, 1, 6, 4, 7] = out272 := by decide +kernel

def out273 : List Schedule := []

theorem checked273 : fastSearch 0 11 [0, 2, 5, 3, 6, 4, 1, 7] = out273 := by decide +kernel

def out274 : List Schedule := []

theorem checked274 : fastSearch 0 11 [2, 0, 5, 3, 6, 4, 1, 7] = out274 := by decide +kernel

def out275 : List Schedule := []

theorem checked275 : fastSearch 0 11 [5, 2, 0, 3, 6, 4, 1, 7] = out275 := by decide +kernel

def out276 : List Schedule := []

theorem checked276 : fastSearch 0 11 [0, 5, 2, 3, 1, 4, 7, 6] = out276 := by decide +kernel

def out277 : List Schedule := []

theorem checked277 : fastSearch 0 11 [0, 2, 5, 3, 4, 1, 7, 6] = out277 := by decide +kernel

def out278 : List Schedule := []

theorem checked278 : fastSearch 0 11 [5, 2, 0, 3, 4, 1, 7, 6] = out278 := by decide +kernel

def out279 : List Schedule := []

theorem checked279 : fastSearch 0 11 [0, 2, 5, 3, 1, 7, 6, 4] = out279 := by decide +kernel

end MarkedDeterminantCoverage0
