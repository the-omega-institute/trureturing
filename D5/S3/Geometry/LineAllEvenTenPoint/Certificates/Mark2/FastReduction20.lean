/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction20
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction20.checked400
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out400 : List Schedule := []

theorem checked400 : fastSearch 2 12 [3, 1, 0, 2, 6, 5, 4, 7] = out400 := by decide +kernel

def out401 : List Schedule := [[[[3], [1], [0, 6], [2], [5], [4, 7]], [[3], [1], [6], [0, 2, 5], [7], [4]], [[3], [1, 6], [5], [2], [0, 7], [4]], [[3], [6], [1, 5], [2], [7], [0, 4]], [[3], [6], [5], [1, 2, 7], [4], [0]], [[3, 6], [5], [7], [2], [1, 4], [0]], [[6], [3, 5, 7], [2, 4], [1], [0]], [[6, 7], [5], [3, 4], [2], [1], [0]]], [[[3], [1], [0, 6], [2], [5], [4, 7]], [[3], [1, 6], [0, 2, 5, 7], [4]], [[3, 6], [1, 7], [5], [2], [0], [4]], [[6], [3, 7], [1, 5], [2], [0], [4]], [[6], [7], [3, 5], [1], [2], [0, 4]], [[6], [7], [5], [3], [1, 2, 4], [0]], [[6, 7], [5], [3, 4], [2], [1], [0]]]]

theorem checked401 : fastSearch 2 12 [3, 1, 0, 6, 2, 5, 4, 7] = out401 := by decide +kernel

def out402 : List Schedule := []

theorem checked402 : fastSearch 2 12 [1, 0, 3, 2, 6, 5, 7, 4] = out402 := by decide +kernel

def out403 : List Schedule := [[[[0, 3], [6], [2], [1, 5], [7], [4]], [[3], [0, 6], [2], [5], [1, 7], [4]], [[3], [6], [0, 2, 5], [7], [1], [4]], [[3, 6], [5], [2], [0, 7], [1], [4]], [[6], [3], [5], [2, 7], [0, 1, 4]], [[6], [3, 5, 7], [2, 4], [1], [0]], [[6, 7], [5], [3, 4], [2], [1], [0]]]]

theorem checked403 : fastSearch 2 11 [0, 3, 6, 2, 1, 5, 7, 4] = out403 := by decide +kernel

def out404 : List Schedule := []

theorem checked404 : fastSearch 2 11 [3, 0, 1, 2, 6, 7, 5, 4] = out404 := by decide +kernel

def out405 : List Schedule := []

theorem checked405 : fastSearch 2 11 [3, 0, 6, 2, 1, 7, 5, 4] = out405 := by decide +kernel

theorem next406 : fastNext 2 [0, 3, 1, 2, 6, 5, 7, 4] = [[[0], [3], [1, 2, 6], [5], [7], [4]], [[0, 3], [1], [2], [6], [5, 7], [4]], [[0, 3], [1, 2, 6], [5, 7], [4]]] := by decide +kernel

theorem next407 : fastNext 2 [0, 1, 3, 2, 6, 5, 4, 7] = [[[0, 1, 3], [2], [6], [5], [4], [7]], [[0, 1, 3], [2, 6], [5], [4], [7]], [[0, 1], [3], [2], [6], [5], [4, 7]], [[0], [1, 3], [2], [6], [5], [4, 7]]] := by decide +kernel

def out408 : List Schedule := []

theorem checked408 : fastSearch 2 13 [0, 3, 2, 1, 6, 5, 4, 7] = out408 := by decide +kernel

def out409 : List Schedule := []

theorem checked409 : fastSearch 2 13 [3, 2, 1, 0, 6, 5, 4, 7] = out409 := by decide +kernel

def out410 : List Schedule := []

theorem checked410 : fastSearch 2 13 [0, 2, 1, 6, 5, 4, 3, 7] = out410 := by decide +kernel

def out411 : List Schedule := []

theorem checked411 : fastSearch 2 13 [2, 1, 0, 6, 5, 4, 3, 7] = out411 := by decide +kernel

def out412 : List Schedule := []

theorem checked412 : fastSearch 2 13 [0, 1, 6, 5, 4, 3, 2, 7] = out412 := by decide +kernel

def out413 : List Schedule := []

theorem checked413 : fastSearch 2 13 [1, 0, 6, 5, 4, 3, 2, 7] = out413 := by decide +kernel

def out414 : List Schedule := []

theorem checked414 : fastSearch 2 13 [0, 6, 5, 4, 3, 2, 1, 7] = out414 := by decide +kernel

def out415 : List Schedule := []

theorem checked415 : fastSearch 2 13 [6, 5, 4, 3, 2, 1, 0, 7] = out415 := by decide +kernel

def out416 : List Schedule := []

theorem checked416 : fastSearch 2 11 [3, 1, 2, 4, 0, 5, 7, 6] = out416 := by decide +kernel

def out417 : List Schedule := []

theorem checked417 : fastSearch 2 11 [1, 3, 2, 5, 4, 0, 7, 6] = out417 := by decide +kernel

def out418 : List Schedule := []

theorem checked418 : fastSearch 2 11 [3, 1, 2, 0, 4, 7, 5, 6] = out418 := by decide +kernel

def out419 : List Schedule := []

theorem checked419 : fastSearch 2 11 [1, 3, 2, 4, 0, 7, 5, 6] = out419 := by decide +kernel

end MarkedDeterminantCoverage2
