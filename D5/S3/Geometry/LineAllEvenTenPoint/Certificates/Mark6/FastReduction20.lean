/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction20
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction20.checked400
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out400 : List Schedule := []

theorem checked400 : fastSearch 6 11 [0, 5, 2, 3, 7, 6, 4, 1] = out400 := by decide +kernel

def out401 : List Schedule := []

theorem checked401 : fastSearch 6 11 [5, 2, 0, 3, 7, 6, 4, 1] = out401 := by decide +kernel

theorem next402 : fastNext 6 [0, 2, 5, 3, 1, 4, 6, 7] = [[[0, 2, 5], [3], [1], [4], [6], [7]], [[0, 2], [5], [3], [1, 4], [6], [7]], [[0], [2, 5], [3], [1, 4], [6], [7]], [[0, 2, 5], [3], [1], [4, 6], [7]], [[0, 2, 5], [3], [1, 4, 6], [7]], [[0, 2, 5], [3], [1], [4], [6, 7]], [[0], [2], [5], [3], [1], [4, 6, 7]], [[0, 2, 5], [3], [1], [4, 6, 7]], [[0, 2], [5], [3], [1, 4, 6, 7]], [[0], [2, 5], [3], [1, 4, 6, 7]], [[0, 2, 5], [3], [1, 4, 6, 7]]] := by decide +kernel

def out403 : List Schedule := []

theorem checked403 : fastSearch 6 12 [0, 2, 5, 3, 1, 6, 4, 7] = out403 := by decide +kernel

def out404 : List Schedule := []

theorem checked404 : fastSearch 6 11 [2, 0, 5, 3, 4, 1, 7, 6] = out404 := by decide +kernel

def out405 : List Schedule := []

theorem checked405 : fastSearch 6 11 [0, 5, 2, 3, 4, 1, 7, 6] = out405 := by decide +kernel

def out406 : List Schedule := []

theorem checked406 : fastSearch 6 11 [2, 0, 5, 3, 1, 7, 4, 6] = out406 := by decide +kernel

def out407 : List Schedule := []

theorem checked407 : fastSearch 6 11 [0, 5, 2, 3, 1, 7, 4, 6] = out407 := by decide +kernel

def out408 : List Schedule := []

theorem checked408 : fastSearch 6 11 [0, 2, 5, 3, 7, 4, 1, 6] = out408 := by decide +kernel

def out409 : List Schedule := []

theorem checked409 : fastSearch 6 11 [5, 2, 0, 3, 7, 4, 1, 6] = out409 := by decide +kernel

theorem next410 : fastNext 6 [0, 2, 5, 3, 1, 4, 7, 6] = [[[0, 2, 5], [3], [1], [4], [7], [6]], [[0, 2], [5], [3], [1, 4], [7], [6]], [[0], [2, 5], [3], [1, 4], [7], [6]], [[0, 2], [5], [3], [1], [4, 7], [6]], [[0], [2, 5], [3], [1], [4, 7], [6]], [[0], [2], [5], [3], [1, 4, 7], [6]], [[0, 2, 5], [3], [1, 4, 7], [6]]] := by decide +kernel

def out411 : List Schedule := []

theorem checked411 : fastSearch 6 12 [0, 2, 1, 3, 5, 7, 6, 4] = out411 := by decide +kernel

def out412 : List Schedule := []

theorem checked412 : fastSearch 6 12 [2, 0, 3, 1, 5, 7, 6, 4] = out412 := by decide +kernel

def out413 : List Schedule := []

theorem checked413 : fastSearch 6 12 [2, 0, 1, 5, 3, 7, 6, 4] = out413 := by decide +kernel

def out414 : List Schedule := []

theorem checked414 : fastSearch 6 12 [0, 2, 5, 3, 1, 7, 6, 4] = out414 := by decide +kernel

def out415 : List Schedule := []

theorem checked415 : fastSearch 6 12 [2, 0, 5, 3, 1, 7, 6, 4] = out415 := by decide +kernel

theorem next416 : fastNext 6 [0, 2, 1, 3, 5, 4, 6, 7] = [[[0, 2], [1, 3], [5], [4], [6], [7]], [[0, 2], [1], [3, 5], [4], [6], [7]], [[0], [2], [1, 3, 5], [4], [6], [7]], [[0], [2], [1, 3, 5], [4, 6], [7]], [[0], [2], [1, 3, 5], [4], [6, 7]], [[0], [2], [1], [3], [5], [4, 6, 7]], [[0, 2], [1, 3], [5], [4, 6, 7]], [[0, 2], [1], [3, 5], [4, 6, 7]], [[0], [2], [1, 3, 5], [4, 6, 7]], [[0, 2], [1, 3, 5], [4, 6, 7]]] := by decide +kernel

def out417 : List Schedule := []

theorem checked417 : fastSearch 6 12 [3, 1, 0, 2, 5, 4, 6, 7] = out417 := by decide +kernel

def out418 : List Schedule := []

theorem checked418 : fastSearch 6 11 [1, 5, 3, 0, 2, 4, 6, 7] = out418 := by decide +kernel

def out419 : List Schedule := []

theorem checked419 : fastSearch 6 11 [1, 3, 0, 5, 4, 2, 6, 7] = out419 := by decide +kernel

end MarkedDeterminantCoverage6
