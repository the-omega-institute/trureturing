/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction16
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction16.checked320
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out320 : List Schedule := []

theorem checked320 : fastSearch 0 10 [3, 2, 0, 5, 7, 6, 1, 4] = out320 := by decide +kernel

def out321 : List Schedule := []

theorem checked321 : fastSearch 0 10 [0, 5, 3, 2, 7, 6, 1, 4] = out321 := by decide +kernel

def out322 : List Schedule := []

theorem checked322 : fastSearch 0 10 [5, 3, 2, 0, 7, 6, 1, 4] = out322 := by decide +kernel

theorem next323 : fastNext 0 [0, 2, 3, 5, 1, 6, 7, 4] = [[[0], [2, 3, 5], [1], [6], [7], [4]], [[0], [2, 3], [5], [1, 6], [7], [4]], [[0], [2], [3, 5], [1, 6], [7], [4]], [[0, 2, 3, 5], [1, 6], [7], [4]], [[0], [2, 3], [5], [1], [6, 7], [4]], [[0], [2], [3, 5], [1], [6, 7], [4]], [[0, 2, 3, 5], [1], [6, 7], [4]], [[0], [2], [3], [5], [1, 6, 7], [4]], [[0, 2], [3], [5], [1, 6, 7], [4]], [[0, 2, 3], [5], [1, 6, 7], [4]], [[0], [2, 3, 5], [1, 6, 7], [4]], [[0, 2, 3, 5], [1, 6, 7], [4]]] := by decide +kernel

def out324 : List Schedule := []

theorem checked324 : fastSearch 0 11 [3, 2, 0, 5, 1, 6, 7, 4] = out324 := by decide +kernel

def out325 : List Schedule := []

theorem checked325 : fastSearch 0 11 [0, 2, 3, 1, 6, 5, 7, 4] = out325 := by decide +kernel

def out326 : List Schedule := []

theorem checked326 : fastSearch 0 11 [3, 2, 0, 1, 6, 5, 7, 4] = out326 := by decide +kernel

def out327 : List Schedule := []

theorem checked327 : fastSearch 0 11 [0, 3, 2, 6, 5, 1, 7, 4] = out327 := by decide +kernel

def out328 : List Schedule := []

theorem checked328 : fastSearch 0 11 [3, 2, 0, 6, 5, 1, 7, 4] = out328 := by decide +kernel

theorem next329 : fastNext 0 [0, 2, 3, 1, 5, 6, 4, 7] = [[[0], [2, 3], [1, 5], [6], [4], [7]], [[0], [2, 3], [1], [5, 6], [4], [7]], [[0], [2], [3], [1, 5, 6], [4], [7]], [[0, 2], [3], [1, 5, 6], [4], [7]], [[0, 2, 3], [1, 5, 6], [4], [7]], [[0], [2, 3], [1], [5], [6], [4, 7]], [[0], [2], [3], [1, 5], [6], [4, 7]], [[0, 2, 3], [1, 5], [6], [4, 7]], [[0], [2], [3], [1], [5, 6], [4, 7]], [[0, 2, 3], [1], [5, 6], [4, 7]], [[0], [2, 3], [1, 5, 6], [4, 7]], [[0, 2, 3], [1, 5, 6], [4, 7]]] := by decide +kernel

def out330 : List Schedule := []

theorem checked330 : fastSearch 0 9 [0, 5, 6, 2, 3, 1, 4, 7] = out330 := by decide +kernel

def out331 : List Schedule := []

theorem checked331 : fastSearch 0 9 [0, 5, 6, 2, 1, 4, 3, 7] = out331 := by decide +kernel

def out332 : List Schedule := []

theorem checked332 : fastSearch 0 9 [0, 5, 2, 6, 4, 3, 1, 7] = out332 := by decide +kernel

def out333 : List Schedule := []

theorem checked333 : fastSearch 0 9 [5, 0, 2, 6, 4, 3, 1, 7] = out333 := by decide +kernel

def out334 : List Schedule := []

theorem checked334 : fastSearch 0 9 [0, 5, 6, 2, 1, 3, 7, 4] = out334 := by decide +kernel

def out335 : List Schedule := []

theorem checked335 : fastSearch 0 9 [5, 0, 6, 2, 3, 1, 7, 4] = out335 := by decide +kernel

def out336 : List Schedule := []

theorem checked336 : fastSearch 0 9 [0, 5, 2, 6, 1, 7, 4, 3] = out336 := by decide +kernel

def out337 : List Schedule := []

theorem checked337 : fastSearch 0 9 [5, 0, 2, 6, 1, 7, 4, 3] = out337 := by decide +kernel

def out338 : List Schedule := []

theorem checked338 : fastSearch 0 9 [5, 0, 2, 6, 7, 4, 3, 1] = out338 := by decide +kernel

def out339 : List Schedule := []

theorem checked339 : fastSearch 0 9 [5, 0, 6, 2, 7, 4, 3, 1] = out339 := by decide +kernel

end MarkedDeterminantCoverage0
