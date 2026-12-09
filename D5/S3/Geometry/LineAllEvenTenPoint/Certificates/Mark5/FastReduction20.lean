/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction20
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction20.checked400
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out400 : List Schedule := []

theorem checked400 : fastSearch 5 13 [1, 0, 2, 6, 5, 4, 3, 7] = out400 := by decide +kernel

def out401 : List Schedule := [[[[0], [2], [1, 6], [5], [4], [3, 7]], [[0, 2, 6], [1, 5], [4], [7], [3]], [[6], [2], [0, 5], [1, 4, 7], [3]], [[6], [2], [5], [0, 7], [4], [1, 3]], [[6], [2, 5, 7], [0], [4], [3], [1]], [[6, 7], [5], [2], [0, 4], [3], [1]], [[7], [6], [5], [2, 4], [0, 3], [1]], [[7], [6], [5], [4], [2, 3], [0, 1]]]]

theorem checked401 : fastSearch 5 13 [0, 2, 1, 6, 5, 4, 3, 7] = out401 := by decide +kernel

def out402 : List Schedule := []

theorem checked402 : fastSearch 5 13 [2, 1, 0, 6, 5, 4, 3, 7] = out402 := by decide +kernel

def out403 : List Schedule := []

theorem checked403 : fastSearch 5 13 [0, 1, 6, 5, 4, 3, 2, 7] = out403 := by decide +kernel

def out404 : List Schedule := []

theorem checked404 : fastSearch 5 13 [1, 0, 6, 5, 4, 3, 2, 7] = out404 := by decide +kernel

def out405 : List Schedule := []

theorem checked405 : fastSearch 5 13 [0, 6, 5, 4, 3, 2, 1, 7] = out405 := by decide +kernel

def out406 : List Schedule := []

theorem checked406 : fastSearch 5 13 [6, 5, 4, 3, 2, 1, 0, 7] = out406 := by decide +kernel

def out407 : List Schedule := []

theorem checked407 : fastSearch 5 12 [1, 3, 2, 0, 4, 5, 7, 6] = out407 := by decide +kernel

def out408 : List Schedule := []

theorem checked408 : fastSearch 5 12 [1, 3, 2, 0, 5, 4, 7, 6] = out408 := by decide +kernel

def out409 : List Schedule := []

theorem checked409 : fastSearch 5 12 [1, 5, 4, 3, 2, 0, 7, 6] = out409 := by decide +kernel

def out410 : List Schedule := []

theorem checked410 : fastSearch 5 11 [3, 1, 2, 4, 0, 7, 5, 6] = out410 := by decide +kernel

def out411 : List Schedule := []

theorem checked411 : fastSearch 5 11 [3, 1, 2, 0, 7, 4, 5, 6] = out411 := by decide +kernel

def out412 : List Schedule := []

theorem checked412 : fastSearch 5 11 [1, 3, 2, 7, 4, 0, 5, 6] = out412 := by decide +kernel

def out413 : List Schedule := []

theorem checked413 : fastSearch 5 11 [1, 3, 2, 7, 4, 0, 6, 5] = out413 := by decide +kernel

theorem next414 : fastNext 5 [1, 3, 2, 0, 4, 7, 5, 6] = [[[1, 3], [2], [0, 4], [7], [5], [6]], [[1, 3], [2], [0], [4, 7], [5], [6]], [[1], [3], [2], [0, 4, 7], [5], [6]], [[1], [3], [2], [0, 4, 7], [5, 6]]] := by decide +kernel

def out415 : List Schedule := []

theorem checked415 : fastSearch 5 12 [1, 0, 4, 3, 2, 7, 5, 6] = out415 := by decide +kernel

def out416 : List Schedule := []

theorem checked416 : fastSearch 5 12 [1, 4, 3, 2, 0, 7, 5, 6] = out416 := by decide +kernel

def out417 : List Schedule := []

theorem checked417 : fastSearch 5 11 [1, 3, 2, 0, 7, 5, 4, 6] = out417 := by decide +kernel

def out418 : List Schedule := []

theorem checked418 : fastSearch 5 11 [1, 2, 0, 7, 3, 5, 4, 6] = out418 := by decide +kernel

def out419 : List Schedule := []

theorem checked419 : fastSearch 5 11 [1, 0, 7, 3, 2, 5, 4, 6] = out419 := by decide +kernel

end MarkedDeterminantCoverage5
