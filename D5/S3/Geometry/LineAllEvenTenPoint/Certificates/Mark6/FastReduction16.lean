/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction16
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction16.checked320
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out320 : List Schedule := []

theorem checked320 : fastSearch 6 12 [1, 3, 2, 0, 5, 4, 6, 7] = out320 := by decide +kernel

def out321 : List Schedule := []

theorem checked321 : fastSearch 6 11 [2, 1, 5, 0, 3, 4, 6, 7] = out321 := by decide +kernel

def out322 : List Schedule := []

theorem checked322 : fastSearch 6 10 [5, 2, 1, 0, 4, 3, 6, 7] = out322 := by decide +kernel

def out323 : List Schedule := []

theorem checked323 : fastSearch 6 10 [2, 1, 5, 4, 0, 3, 6, 7] = out323 := by decide +kernel

def out324 : List Schedule := []

theorem checked324 : fastSearch 6 10 [1, 5, 2, 4, 0, 3, 6, 7] = out324 := by decide +kernel

def out325 : List Schedule := []

theorem checked325 : fastSearch 6 10 [5, 2, 1, 0, 4, 6, 3, 7] = out325 := by decide +kernel

def out326 : List Schedule := []

theorem checked326 : fastSearch 6 10 [5, 2, 1, 0, 4, 3, 7, 6] = out326 := by decide +kernel

def out327 : List Schedule := []

theorem checked327 : fastSearch 6 10 [1, 2, 5, 0, 4, 7, 6, 3] = out327 := by decide +kernel

def out328 : List Schedule := []

theorem checked328 : fastSearch 6 10 [5, 2, 1, 0, 4, 7, 6, 3] = out328 := by decide +kernel

def out329 : List Schedule := []

theorem checked329 : fastSearch 6 10 [2, 1, 5, 4, 0, 7, 6, 3] = out329 := by decide +kernel

def out330 : List Schedule := []

theorem checked330 : fastSearch 6 10 [1, 5, 2, 4, 0, 7, 6, 3] = out330 := by decide +kernel

def out331 : List Schedule := []

theorem checked331 : fastSearch 6 10 [5, 2, 1, 4, 0, 7, 6, 3] = out331 := by decide +kernel

theorem next332 : fastNext 6 [1, 2, 5, 0, 4, 3, 6, 7] = [[[1, 2, 5], [0], [4], [3], [6], [7]], [[1, 2], [5], [0, 4], [3], [6], [7]], [[1], [2, 5], [0, 4], [3], [6], [7]], [[1, 2, 5], [0], [4], [3, 6], [7]], [[1, 2, 5], [0], [4], [3], [6, 7]], [[1], [2], [5], [0], [4], [3, 6, 7]], [[1, 2, 5], [0], [4], [3, 6, 7]], [[1, 2], [5], [0, 4], [3, 6, 7]], [[1], [2, 5], [0, 4], [3, 6, 7]], [[1, 2, 5], [0, 4], [3, 6, 7]]] := by decide +kernel

def out333 : List Schedule := []

theorem checked333 : fastSearch 6 11 [2, 1, 5, 0, 6, 4, 3, 7] = out333 := by decide +kernel

def out334 : List Schedule := []

theorem checked334 : fastSearch 6 11 [2, 1, 5, 0, 4, 3, 7, 6] = out334 := by decide +kernel

def out335 : List Schedule := []

theorem checked335 : fastSearch 6 11 [1, 2, 0, 5, 3, 7, 6, 4] = out335 := by decide +kernel

def out336 : List Schedule := []

theorem checked336 : fastSearch 6 11 [2, 1, 5, 0, 3, 7, 6, 4] = out336 := by decide +kernel

def out337 : List Schedule := []

theorem checked337 : fastSearch 6 11 [2, 1, 0, 5, 7, 6, 4, 3] = out337 := by decide +kernel

def out338 : List Schedule := []

theorem checked338 : fastSearch 6 11 [1, 2, 5, 0, 7, 6, 4, 3] = out338 := by decide +kernel

def out339 : List Schedule := []

theorem checked339 : fastSearch 6 11 [2, 1, 5, 0, 7, 6, 4, 3] = out339 := by decide +kernel

end MarkedDeterminantCoverage6
