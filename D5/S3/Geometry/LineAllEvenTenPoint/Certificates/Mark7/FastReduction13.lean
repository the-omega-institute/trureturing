/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction13
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction13.checked260
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out260 : List Schedule := []

theorem checked260 : fastSearch 7 10 [4, 3, 0, 2, 6, 7, 5, 1] = out260 := by decide +kernel

def out261 : List Schedule := []

theorem checked261 : fastSearch 7 10 [3, 0, 4, 6, 2, 7, 5, 1] = out261 := by decide +kernel

def out262 : List Schedule := []

theorem checked262 : fastSearch 7 10 [0, 4, 3, 6, 2, 7, 5, 1] = out262 := by decide +kernel

def out263 : List Schedule := []

theorem checked263 : fastSearch 7 10 [4, 3, 0, 6, 2, 7, 5, 1] = out263 := by decide +kernel

theorem next264 : fastNext 7 [0, 3, 4, 2, 6, 1, 5, 7] = [[[0, 3, 4], [2], [6], [1], [5], [7]], [[0, 3], [4], [2, 6], [1], [5], [7]], [[0], [3, 4], [2, 6], [1], [5], [7]], [[0, 3], [4], [2], [6], [1, 5], [7]], [[0], [3, 4], [2], [6], [1, 5], [7]], [[0], [3], [4], [2, 6], [1, 5], [7]], [[0, 3, 4], [2, 6], [1, 5], [7]], [[0, 3, 4], [2], [6], [1], [5, 7]], [[0, 3, 4], [2], [6], [1, 5, 7]], [[0, 3], [4], [2, 6], [1, 5, 7]], [[0], [3, 4], [2, 6], [1, 5, 7]], [[0, 3, 4], [2, 6], [1, 5, 7]]] := by decide +kernel

def out265 : List Schedule := []

theorem checked265 : fastSearch 7 11 [3, 0, 4, 2, 6, 1, 7, 5] = out265 := by decide +kernel

theorem next266 : fastNext 7 [0, 3, 2, 4, 1, 6, 5, 7] = [[[0, 3], [2, 4], [1], [6], [5], [7]], [[0, 3], [2], [4], [1, 6], [5], [7]], [[0], [3], [2, 4], [1, 6], [5], [7]], [[0, 3], [2, 4], [1, 6], [5, 7]]] := by decide +kernel

def out267 : List Schedule := []

theorem checked267 : fastSearch 7 12 [0, 3, 2, 1, 6, 5, 4, 7] = out267 := by decide +kernel

def out268 : List Schedule := []

theorem checked268 : fastSearch 7 12 [0, 3, 2, 5, 4, 1, 7, 6] = out268 := by decide +kernel

def out269 : List Schedule := []

theorem checked269 : fastSearch 7 12 [3, 0, 2, 4, 1, 7, 6, 5] = out269 := by decide +kernel

def out270 : List Schedule := []

theorem checked270 : fastSearch 7 12 [3, 0, 2, 1, 7, 6, 5, 4] = out270 := by decide +kernel

def out271 : List Schedule := []

theorem checked271 : fastSearch 7 12 [0, 3, 2, 7, 6, 5, 4, 1] = out271 := by decide +kernel

def out272 : List Schedule := []

theorem checked272 : fastSearch 7 12 [3, 0, 2, 7, 6, 5, 4, 1] = out272 := by decide +kernel

theorem next273 : fastNext 7 [0, 3, 2, 1, 4, 5, 6, 7] = [[[0, 3], [2], [1, 4], [5], [6], [7]], [[0, 3], [2], [1], [4, 5], [6], [7]], [[0], [3], [2], [1, 4, 5], [6], [7]], [[0, 3], [2], [1], [4], [5, 6], [7]], [[0], [3], [2], [1, 4], [5, 6], [7]], [[0], [3], [2], [1], [4, 5, 6], [7]], [[0], [3], [2], [1, 4, 5], [6, 7]], [[0, 3], [2], [1, 4], [5, 6, 7]], [[0, 3], [2], [1], [4, 5, 6, 7]], [[0], [3], [2], [1, 4, 5, 6, 7]], [[0, 3], [2], [1, 4, 5, 6, 7]]] := by decide +kernel

def out274 : List Schedule := []

theorem checked274 : fastSearch 7 11 [4, 1, 2, 3, 0, 5, 6, 7] = out274 := by decide +kernel

def out275 : List Schedule := []

theorem checked275 : fastSearch 7 11 [4, 1, 2, 0, 5, 3, 6, 7] = out275 := by decide +kernel

def out276 : List Schedule := []

theorem checked276 : fastSearch 7 11 [1, 4, 2, 5, 3, 0, 6, 7] = out276 := by decide +kernel

def out277 : List Schedule := []

theorem checked277 : fastSearch 7 11 [4, 1, 2, 0, 3, 6, 5, 7] = out277 := by decide +kernel

def out278 : List Schedule := []

theorem checked278 : fastSearch 7 11 [1, 4, 2, 3, 0, 6, 5, 7] = out278 := by decide +kernel

def out279 : List Schedule := []

theorem checked279 : fastSearch 7 11 [1, 4, 2, 0, 6, 5, 3, 7] = out279 := by decide +kernel

end MarkedDeterminantCoverage7
