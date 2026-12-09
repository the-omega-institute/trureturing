/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction16
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction16.checked320
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out320 : List Schedule := []

theorem checked320 : fastSearch 1 10 [0, 1, 4, 6, 2, 7, 5, 3] = out320 := by decide +kernel

def out321 : List Schedule := []

theorem checked321 : fastSearch 1 10 [4, 1, 0, 6, 2, 7, 5, 3] = out321 := by decide +kernel

def out322 : List Schedule := []

theorem checked322 : fastSearch 1 10 [0, 1, 4, 2, 7, 6, 5, 3] = out322 := by decide +kernel

def out323 : List Schedule := []

theorem checked323 : fastSearch 1 10 [4, 1, 0, 2, 7, 6, 5, 3] = out323 := by decide +kernel

def out324 : List Schedule := []

theorem checked324 : fastSearch 1 10 [4, 1, 0, 7, 6, 2, 5, 3] = out324 := by decide +kernel

theorem next325 : fastNext 1 [0, 1, 4, 2, 6, 7, 3, 5] = [[[0, 1, 4], [2], [6], [7], [3], [5]], [[0], [1], [4], [2, 6, 7], [3], [5]], [[0, 1], [4], [2, 6, 7], [3], [5]], [[0], [1, 4], [2, 6, 7], [3], [5]], [[0, 1, 4], [2, 6, 7], [3], [5]], [[0], [1], [4], [2, 6], [7], [3, 5]], [[0, 1, 4], [2, 6], [7], [3, 5]], [[0], [1], [4], [2], [6, 7], [3, 5]], [[0, 1, 4], [2], [6, 7], [3, 5]], [[0, 1, 4], [2, 6, 7], [3, 5]]] := by decide +kernel

def out326 : List Schedule := []

theorem checked326 : fastSearch 1 11 [4, 2, 1, 0, 6, 7, 3, 5] = out326 := by decide +kernel

def out327 : List Schedule := []

theorem checked327 : fastSearch 1 10 [2, 1, 0, 6, 4, 7, 3, 5] = out327 := by decide +kernel

def out328 : List Schedule := []

theorem checked328 : fastSearch 1 10 [0, 1, 6, 2, 7, 4, 3, 5] = out328 := by decide +kernel

def out329 : List Schedule := []

theorem checked329 : fastSearch 1 10 [6, 2, 1, 0, 7, 4, 3, 5] = out329 := by decide +kernel

def out330 : List Schedule := []

theorem checked330 : fastSearch 1 10 [0, 1, 6, 2, 4, 7, 5, 3] = out330 := by decide +kernel

def out331 : List Schedule := []

theorem checked331 : fastSearch 1 10 [6, 2, 1, 0, 4, 7, 5, 3] = out331 := by decide +kernel

def out332 : List Schedule := []

theorem checked332 : fastSearch 1 10 [0, 1, 2, 6, 7, 4, 5, 3] = out332 := by decide +kernel

def out333 : List Schedule := []

theorem checked333 : fastSearch 1 10 [2, 1, 0, 6, 7, 4, 5, 3] = out333 := by decide +kernel

def out334 : List Schedule := []

theorem checked334 : fastSearch 1 10 [1, 0, 6, 2, 7, 4, 5, 3] = out334 := by decide +kernel

def out335 : List Schedule := []

theorem checked335 : fastSearch 1 10 [0, 6, 2, 1, 7, 4, 5, 3] = out335 := by decide +kernel

def out336 : List Schedule := []

theorem checked336 : fastSearch 1 10 [6, 2, 1, 0, 7, 4, 5, 3] = out336 := by decide +kernel

theorem next337 : fastNext 1 [0, 1, 2, 6, 4, 7, 3, 5] = [[[0, 1, 2], [6], [4], [7], [3], [5]], [[0], [1], [2, 6], [4, 7], [3], [5]], [[0, 1, 2, 6], [4, 7], [3], [5]], [[0], [1], [2, 6], [4], [7], [3, 5]], [[0, 1, 2, 6], [4], [7], [3, 5]], [[0], [1], [2], [6], [4, 7], [3, 5]], [[0, 1, 2], [6], [4, 7], [3, 5]], [[0, 1], [2, 6], [4, 7], [3, 5]], [[0], [1, 2, 6], [4, 7], [3, 5]], [[0, 1, 2, 6], [4, 7], [3, 5]]] := by decide +kernel

def out338 : List Schedule := []

theorem checked338 : fastSearch 1 11 [2, 1, 0, 6, 4, 7, 3, 5] = out338 := by decide +kernel

def out339 : List Schedule := []

theorem checked339 : fastSearch 1 11 [0, 6, 4, 2, 1, 7, 3, 5] = out339 := by decide +kernel

end MarkedDeterminantCoverage1
