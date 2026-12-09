/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction20
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction20.checked400
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out400 : List Schedule := []

theorem checked400 : fastSearch 1 12 [3, 2, 1, 0, 6, 5, 7, 4] = out400 := by decide +kernel

def out401 : List Schedule := []

theorem checked401 : fastSearch 1 11 [2, 1, 0, 6, 3, 5, 7, 4] = out401 := by decide +kernel

def out402 : List Schedule := []

theorem checked402 : fastSearch 1 11 [0, 1, 6, 2, 5, 3, 7, 4] = out402 := by decide +kernel

def out403 : List Schedule := []

theorem checked403 : fastSearch 1 11 [6, 2, 1, 0, 5, 3, 7, 4] = out403 := by decide +kernel

def out404 : List Schedule := []

theorem checked404 : fastSearch 1 11 [0, 1, 6, 2, 3, 7, 5, 4] = out404 := by decide +kernel

def out405 : List Schedule := []

theorem checked405 : fastSearch 1 11 [6, 2, 1, 0, 3, 7, 5, 4] = out405 := by decide +kernel

def out406 : List Schedule := []

theorem checked406 : fastSearch 1 11 [0, 1, 2, 6, 7, 5, 3, 4] = out406 := by decide +kernel

def out407 : List Schedule := []

theorem checked407 : fastSearch 1 11 [1, 0, 2, 6, 7, 5, 3, 4] = out407 := by decide +kernel

def out408 : List Schedule := []

theorem checked408 : fastSearch 1 11 [0, 2, 1, 6, 7, 5, 3, 4] = out408 := by decide +kernel

def out409 : List Schedule := []

theorem checked409 : fastSearch 1 11 [2, 1, 0, 6, 7, 5, 3, 4] = out409 := by decide +kernel

def out410 : List Schedule := []

theorem checked410 : fastSearch 1 11 [0, 6, 2, 1, 7, 5, 3, 4] = out410 := by decide +kernel

def out411 : List Schedule := []

theorem checked411 : fastSearch 1 11 [6, 2, 1, 0, 7, 5, 3, 4] = out411 := by decide +kernel

theorem next412 : fastNext 1 [0, 1, 2, 6, 3, 5, 7, 4] = [[[0, 1, 2], [6], [3], [5], [7], [4]], [[0], [1], [2, 6], [3, 5], [7], [4]], [[0, 1, 2, 6], [3, 5], [7], [4]], [[0], [1], [2, 6], [3], [5, 7], [4]], [[0, 1, 2, 6], [3], [5, 7], [4]], [[0], [1], [2], [6], [3, 5, 7], [4]], [[0, 1], [2], [6], [3, 5, 7], [4]], [[0], [1, 2], [6], [3, 5, 7], [4]], [[0, 1, 2], [6], [3, 5, 7], [4]], [[0], [1, 2, 6], [3, 5, 7], [4]], [[0, 1, 2, 6], [3, 5, 7], [4]]] := by decide +kernel

def out413 : List Schedule := []

theorem checked413 : fastSearch 1 12 [2, 1, 0, 6, 3, 5, 7, 4] = out413 := by decide +kernel

def out414 : List Schedule := []

theorem checked414 : fastSearch 1 12 [0, 6, 3, 2, 1, 5, 7, 4] = out414 := by decide +kernel

def out415 : List Schedule := []

theorem checked415 : fastSearch 1 12 [6, 3, 2, 1, 0, 5, 7, 4] = out415 := by decide +kernel

theorem next416 : fastNext 1 [0, 1, 2, 3, 6, 5, 4, 7] = [[[0, 1, 2], [3], [6], [5], [4], [7]], [[0], [1], [2, 3, 6], [5], [4], [7]], [[0, 1], [2, 3, 6], [5], [4], [7]], [[0, 1, 2, 3, 6], [5], [4], [7]], [[0], [1], [2, 3], [6], [5], [4, 7]], [[0, 1, 2, 3], [6], [5], [4, 7]], [[0], [1], [2], [3, 6], [5], [4, 7]], [[0, 1, 2], [3, 6], [5], [4, 7]], [[0], [1, 2, 3, 6], [5], [4, 7]], [[0, 1, 2, 3, 6], [5], [4, 7]]] := by decide +kernel

def out417 : List Schedule := []

theorem checked417 : fastSearch 1 12 [1, 3, 2, 0, 6, 5, 4, 7] = out417 := by decide +kernel

def out418 : List Schedule := []

theorem checked418 : fastSearch 1 10 [1, 6, 2, 5, 0, 3, 4, 7] = out418 := by decide +kernel

def out419 : List Schedule := []

theorem checked419 : fastSearch 1 10 [1, 6, 2, 0, 5, 4, 3, 7] = out419 := by decide +kernel

end MarkedDeterminantCoverage1
