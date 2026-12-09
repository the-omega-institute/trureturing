/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction16
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction16.checked320
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out320 : List Schedule := []

theorem checked320 : fastSearch 7 9 [4, 1, 2, 5, 6, 0, 3, 7] = out320 := by decide +kernel

def out321 : List Schedule := []

theorem checked321 : fastSearch 7 9 [1, 4, 5, 2, 6, 0, 3, 7] = out321 := by decide +kernel

def out322 : List Schedule := []

theorem checked322 : fastSearch 7 9 [4, 1, 5, 2, 6, 0, 7, 3] = out322 := by decide +kernel

theorem next323 : fastNext 7 [1, 4, 2, 5, 0, 6, 3, 7] = [[[1, 4], [2, 5], [0], [6], [3], [7]], [[1, 4], [2], [5], [0, 6], [3], [7]], [[1], [4], [2, 5], [0, 6], [3], [7]], [[1, 4], [2, 5], [0, 6], [3, 7]]] := by decide +kernel

def out324 : List Schedule := []

theorem checked324 : fastSearch 7 10 [2, 1, 4, 0, 6, 5, 3, 7] = out324 := by decide +kernel

def out325 : List Schedule := []

theorem checked325 : fastSearch 7 10 [1, 4, 2, 0, 6, 5, 3, 7] = out325 := by decide +kernel

def out326 : List Schedule := []

theorem checked326 : fastSearch 7 10 [1, 2, 4, 6, 5, 0, 3, 7] = out326 := by decide +kernel

def out327 : List Schedule := []

theorem checked327 : fastSearch 7 10 [4, 2, 1, 6, 5, 0, 3, 7] = out327 := by decide +kernel

def out328 : List Schedule := []

theorem checked328 : fastSearch 7 10 [4, 2, 1, 0, 5, 6, 7, 3] = out328 := by decide +kernel

def out329 : List Schedule := []

theorem checked329 : fastSearch 7 10 [1, 2, 4, 6, 5, 0, 7, 3] = out329 := by decide +kernel

def out330 : List Schedule := []

theorem checked330 : fastSearch 7 10 [4, 2, 1, 6, 5, 0, 7, 3] = out330 := by decide +kernel

theorem next331 : fastNext 7 [1, 2, 4, 0, 5, 6, 3, 7] = [[[1, 2, 4], [0], [5], [6], [3], [7]], [[1, 2], [4], [0, 5], [6], [3], [7]], [[1], [2, 4], [0, 5], [6], [3], [7]], [[1, 2], [4], [0], [5, 6], [3], [7]], [[1], [2, 4], [0], [5, 6], [3], [7]], [[1], [2], [4], [0, 5, 6], [3], [7]], [[1, 2, 4], [0, 5, 6], [3], [7]], [[1, 2, 4], [0], [5], [6], [3, 7]], [[1], [2], [4], [0, 5, 6], [3, 7]], [[1, 2, 4], [0, 5, 6], [3, 7]]] := by decide +kernel

def out332 : List Schedule := []

theorem checked332 : fastSearch 7 10 [2, 1, 5, 0, 4, 6, 3, 7] = out332 := by decide +kernel

def out333 : List Schedule := []

theorem checked333 : fastSearch 7 10 [2, 1, 0, 5, 6, 4, 3, 7] = out333 := by decide +kernel

def out334 : List Schedule := []

theorem checked334 : fastSearch 7 10 [1, 2, 5, 0, 6, 4, 3, 7] = out334 := by decide +kernel

def out335 : List Schedule := []

theorem checked335 : fastSearch 7 10 [2, 1, 5, 0, 6, 4, 7, 3] = out335 := by decide +kernel

theorem next336 : fastNext 7 [1, 2, 0, 5, 4, 6, 3, 7] = [[[1, 2], [0, 5], [4], [6], [3], [7]], [[1, 2], [0], [5], [4, 6], [3], [7]], [[1], [2], [0, 5], [4, 6], [3], [7]], [[1, 2], [0, 5], [4, 6], [3, 7]]] := by decide +kernel

def out337 : List Schedule := []

theorem checked337 : fastSearch 7 11 [2, 1, 5, 4, 0, 6, 3, 7] = out337 := by decide +kernel

def out338 : List Schedule := []

theorem checked338 : fastSearch 7 11 [1, 2, 5, 4, 0, 3, 7, 6] = out338 := by decide +kernel

def out339 : List Schedule := []

theorem checked339 : fastSearch 7 11 [2, 1, 4, 0, 5, 7, 6, 3] = out339 := by decide +kernel

end MarkedDeterminantCoverage7
