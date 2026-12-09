/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction13
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction13.checked260
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out260 : List Schedule := []

theorem checked260 : fastSearch 1 12 [3, 1, 0, 6, 4, 2, 7, 5] = out260 := by decide +kernel

theorem next261 : fastNext 1 [0, 1, 3, 2, 4, 6, 5, 7] = [[[0, 1, 3], [2], [4], [6], [5], [7]], [[0], [1], [3], [2, 4, 6], [5], [7]], [[0, 1], [3], [2, 4, 6], [5], [7]], [[0], [1, 3], [2, 4, 6], [5], [7]], [[0, 1, 3], [2, 4, 6], [5], [7]], [[0], [1], [3], [2, 4], [6], [5, 7]], [[0, 1, 3], [2, 4], [6], [5, 7]], [[0], [1], [3], [2], [4, 6], [5, 7]], [[0, 1, 3], [2], [4, 6], [5, 7]], [[0, 1, 3], [2, 4, 6], [5, 7]]] := by decide +kernel

def out262 : List Schedule := []

theorem checked262 : fastSearch 1 13 [3, 2, 1, 0, 4, 6, 5, 7] = out262 := by decide +kernel

def out263 : List Schedule := []

theorem checked263 : fastSearch 1 11 [4, 1, 0, 2, 6, 3, 5, 7] = out263 := by decide +kernel

def out264 : List Schedule := []

theorem checked264 : fastSearch 1 10 [4, 1, 0, 6, 2, 5, 3, 7] = out264 := by decide +kernel

def out265 : List Schedule := []

theorem checked265 : fastSearch 1 10 [0, 1, 6, 4, 5, 2, 3, 7] = out265 := by decide +kernel

def out266 : List Schedule := []

theorem checked266 : fastSearch 1 10 [6, 4, 1, 0, 5, 2, 3, 7] = out266 := by decide +kernel

def out267 : List Schedule := []

theorem checked267 : fastSearch 1 10 [0, 1, 6, 4, 2, 5, 7, 3] = out267 := by decide +kernel

def out268 : List Schedule := []

theorem checked268 : fastSearch 1 10 [6, 4, 1, 0, 2, 5, 7, 3] = out268 := by decide +kernel

def out269 : List Schedule := []

theorem checked269 : fastSearch 1 10 [0, 1, 4, 6, 5, 2, 7, 3] = out269 := by decide +kernel

def out270 : List Schedule := []

theorem checked270 : fastSearch 1 10 [4, 1, 0, 6, 5, 2, 7, 3] = out270 := by decide +kernel

def out271 : List Schedule := []

theorem checked271 : fastSearch 1 10 [1, 0, 6, 4, 5, 2, 7, 3] = out271 := by decide +kernel

def out272 : List Schedule := []

theorem checked272 : fastSearch 1 10 [0, 6, 4, 1, 5, 2, 7, 3] = out272 := by decide +kernel

def out273 : List Schedule := []

theorem checked273 : fastSearch 1 10 [6, 4, 1, 0, 5, 2, 7, 3] = out273 := by decide +kernel

theorem next274 : fastNext 1 [0, 1, 4, 6, 2, 5, 3, 7] = [[[0, 1, 4], [6], [2], [5], [3], [7]], [[0], [1], [4, 6], [2, 5], [3], [7]], [[0, 1, 4, 6], [2, 5], [3], [7]], [[0], [1], [4, 6], [2], [5], [3, 7]], [[0, 1, 4, 6], [2], [5], [3, 7]], [[0], [1], [4], [6], [2, 5], [3, 7]], [[0, 1, 4], [6], [2, 5], [3, 7]], [[0, 1], [4, 6], [2, 5], [3, 7]], [[0], [1, 4, 6], [2, 5], [3, 7]], [[0, 1, 4, 6], [2, 5], [3, 7]]] := by decide +kernel

def out275 : List Schedule := []

theorem checked275 : fastSearch 1 11 [4, 1, 0, 6, 2, 5, 3, 7] = out275 := by decide +kernel

def out276 : List Schedule := []

theorem checked276 : fastSearch 1 10 [4, 1, 0, 6, 2, 3, 7, 5] = out276 := by decide +kernel

def out277 : List Schedule := []

theorem checked277 : fastSearch 1 10 [0, 1, 6, 4, 3, 2, 7, 5] = out277 := by decide +kernel

def out278 : List Schedule := []

theorem checked278 : fastSearch 1 10 [6, 4, 1, 0, 3, 2, 7, 5] = out278 := by decide +kernel

def out279 : List Schedule := []

theorem checked279 : fastSearch 1 10 [0, 1, 6, 4, 2, 7, 3, 5] = out279 := by decide +kernel

end MarkedDeterminantCoverage1
