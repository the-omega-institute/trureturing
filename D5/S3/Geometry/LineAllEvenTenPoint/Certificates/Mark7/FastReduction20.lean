/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction20
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction20.checked400
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out400 : List Schedule := []

theorem checked400 : fastSearch 7 10 [1, 5, 4, 0, 2, 6, 7, 3] = out400 := by decide +kernel

theorem next401 : fastNext 7 [1, 0, 4, 5, 2, 6, 3, 7] = [[[1], [0, 4, 5], [2], [6], [3], [7]], [[1], [0, 4], [5], [2, 6], [3], [7]], [[1], [0], [4, 5], [2, 6], [3], [7]], [[1], [0, 4, 5], [2], [6], [3, 7]]] := by decide +kernel

def out402 : List Schedule := []

theorem checked402 : fastSearch 7 11 [1, 4, 0, 5, 2, 7, 6, 3] = out402 := by decide +kernel

theorem next403 : fastNext 7 [1, 0, 4, 2, 5, 3, 6, 7] = [[[1], [0, 4], [2, 5], [3], [6], [7]], [[1], [0, 4], [2], [5], [3, 6], [7]], [[1], [0], [4], [2, 5], [3, 6], [7]], [[1], [0, 4], [2, 5], [3, 6, 7]]] := by decide +kernel

def out404 : List Schedule := []

theorem checked404 : fastSearch 7 10 [2, 4, 1, 3, 0, 6, 5, 7] = out404 := by decide +kernel

def out405 : List Schedule := []

theorem checked405 : fastSearch 7 10 [2, 4, 1, 0, 6, 3, 5, 7] = out405 := by decide +kernel

def out406 : List Schedule := []

theorem checked406 : fastSearch 7 10 [2, 1, 4, 6, 3, 0, 5, 7] = out406 := by decide +kernel

def out407 : List Schedule := []

theorem checked407 : fastSearch 7 10 [2, 1, 4, 6, 3, 0, 7, 5] = out407 := by decide +kernel

theorem next408 : fastNext 7 [2, 1, 4, 0, 3, 6, 5, 7] = [[[2], [1, 4], [0, 3], [6], [5], [7]], [[2], [1, 4], [0], [3, 6], [5], [7]], [[2], [1], [4], [0, 3, 6], [5], [7]], [[2], [1], [4], [0, 3, 6], [5, 7]]] := by decide +kernel

def out409 : List Schedule := []

theorem checked409 : fastSearch 7 11 [2, 1, 0, 4, 6, 3, 5, 7] = out409 := by decide +kernel

def out410 : List Schedule := []

theorem checked410 : fastSearch 7 10 [4, 2, 1, 0, 6, 3, 5, 7] = out410 := by decide +kernel

def out411 : List Schedule := []

theorem checked411 : fastSearch 7 10 [2, 1, 4, 6, 0, 3, 5, 7] = out411 := by decide +kernel

def out412 : List Schedule := []

theorem checked412 : fastSearch 7 9 [4, 1, 6, 2, 0, 3, 5, 7] = out412 := by decide +kernel

def out413 : List Schedule := []

theorem checked413 : fastSearch 7 9 [4, 1, 2, 6, 3, 0, 5, 7] = out413 := by decide +kernel

def out414 : List Schedule := []

theorem checked414 : fastSearch 7 9 [1, 4, 6, 2, 3, 0, 5, 7] = out414 := by decide +kernel

def out415 : List Schedule := []

theorem checked415 : fastSearch 7 9 [4, 1, 2, 6, 0, 5, 3, 7] = out415 := by decide +kernel

def out416 : List Schedule := []

theorem checked416 : fastSearch 7 9 [1, 4, 6, 2, 0, 5, 3, 7] = out416 := by decide +kernel

def out417 : List Schedule := []

theorem checked417 : fastSearch 7 9 [1, 4, 2, 6, 5, 3, 0, 7] = out417 := by decide +kernel

def out418 : List Schedule := []

theorem checked418 : fastSearch 7 9 [4, 1, 6, 2, 5, 3, 0, 7] = out418 := by decide +kernel

def out419 : List Schedule := []

theorem checked419 : fastSearch 7 9 [4, 1, 6, 2, 3, 0, 7, 5] = out419 := by decide +kernel

end MarkedDeterminantCoverage7
