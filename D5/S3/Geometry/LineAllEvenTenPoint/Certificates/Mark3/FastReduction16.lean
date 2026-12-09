/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction16
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction16.checked320
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out320 : List Schedule := []

theorem checked320 : fastSearch 3 10 [5, 0, 2, 3, 4, 1, 7, 6] = out320 := by decide +kernel

def out321 : List Schedule := []

theorem checked321 : fastSearch 3 10 [5, 0, 4, 3, 2, 1, 7, 6] = out321 := by decide +kernel

def out322 : List Schedule := [[[[0, 5], [2, 3, 4, 7], [6], [1]], [[5], [0, 7], [4], [3], [2, 6], [1]], [[5, 7], [0, 4], [3], [6], [2], [1]], [[7], [5], [4], [0, 3, 6], [2], [1]], [[7], [5], [4, 6], [3], [0, 2], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]]]

theorem checked322 : fastSearch 3 10 [0, 5, 2, 3, 4, 7, 6, 1] = out322 := by decide +kernel

def out323 : List Schedule := []

theorem checked323 : fastSearch 3 10 [0, 5, 3, 2, 4, 7, 6, 1] = out323 := by decide +kernel

def out324 : List Schedule := [[[[0, 5], [2, 4], [3], [7], [6], [1]], [[5], [0], [4], [2, 3, 7], [6], [1]], [[5], [0, 4, 7], [3], [2], [6], [1]], [[5, 7], [4], [0], [3], [2, 6], [1]], [[7], [5], [4], [0, 3, 6], [2], [1]], [[7], [5], [4, 6], [3], [0, 2], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]]]

theorem checked324 : fastSearch 3 10 [0, 5, 2, 4, 3, 7, 6, 1] = out324 := by decide +kernel

def out325 : List Schedule := []

theorem checked325 : fastSearch 3 10 [0, 5, 4, 3, 2, 7, 6, 1] = out325 := by decide +kernel

def out326 : List Schedule := []

theorem checked326 : fastSearch 3 10 [5, 0, 4, 3, 2, 7, 6, 1] = out326 := by decide +kernel

theorem next327 : fastNext 3 [0, 5, 2, 3, 4, 1, 6, 7] = [[[0], [5], [2, 3, 4], [1], [6], [7]], [[0, 5], [2], [3], [4], [1, 6], [7]], [[0, 5], [2, 3, 4], [1, 6], [7]], [[0, 5], [2], [3], [4], [1], [6, 7]], [[0, 5], [2, 3, 4], [1], [6, 7]], [[0], [5], [2], [3], [4], [1, 6, 7]], [[0], [5], [2, 3], [4], [1, 6, 7]], [[0], [5], [2], [3, 4], [1, 6, 7]], [[0], [5], [2, 3, 4], [1, 6, 7]], [[0, 5], [2, 3, 4], [1, 6, 7]]] := by decide +kernel

def out328 : List Schedule := []

theorem checked328 : fastSearch 3 8 [6, 5, 2, 3, 0, 1, 4, 7] = out328 := by decide +kernel

def out329 : List Schedule := []

theorem checked329 : fastSearch 3 8 [5, 2, 6, 3, 1, 0, 4, 7] = out329 := by decide +kernel

def out330 : List Schedule := []

theorem checked330 : fastSearch 3 8 [2, 6, 5, 3, 1, 0, 4, 7] = out330 := by decide +kernel

def out331 : List Schedule := [[[[5], [2, 6], [3], [0], [4], [1, 7]], [[5], [6], [2], [3], [0, 4, 7], [1]], [[5], [6], [2, 3, 7], [4], [0], [1]], [[5], [6], [7], [3], [2, 4], [0, 1]], [[5, 6, 7], [3, 4], [2], [1], [0]]], [[[5], [2], [6], [3], [0, 4], [1, 7]], [[5], [2, 6], [3], [4], [0, 7], [1]], [[5], [6], [2, 3, 4, 7], [0, 1]], [[5, 6, 7], [4], [3], [2], [1], [0]]]]

theorem checked331 : fastSearch 3 8 [5, 2, 6, 3, 0, 4, 1, 7] = out331 := by decide +kernel

def out332 : List Schedule := []

theorem checked332 : fastSearch 3 8 [2, 6, 5, 3, 0, 4, 1, 7] = out332 := by decide +kernel

def out333 : List Schedule := []

theorem checked333 : fastSearch 3 8 [2, 5, 6, 3, 4, 1, 0, 7] = out333 := by decide +kernel

def out334 : List Schedule := []

theorem checked334 : fastSearch 3 8 [6, 5, 2, 3, 4, 1, 0, 7] = out334 := by decide +kernel

def out335 : List Schedule := []

theorem checked335 : fastSearch 3 8 [5, 2, 6, 3, 0, 1, 7, 4] = out335 := by decide +kernel

def out336 : List Schedule := []

theorem checked336 : fastSearch 3 8 [2, 6, 5, 3, 0, 1, 7, 4] = out336 := by decide +kernel

def out337 : List Schedule := []

theorem checked337 : fastSearch 3 8 [2, 5, 6, 3, 1, 0, 7, 4] = out337 := by decide +kernel

def out338 : List Schedule := []

theorem checked338 : fastSearch 3 8 [6, 5, 2, 3, 1, 0, 7, 4] = out338 := by decide +kernel

def out339 : List Schedule := [[[[2, 5], [6], [3], [0, 7], [4], [1]], [[5], [2, 6], [3], [7], [0, 4], [1]], [[5], [6], [2, 3, 7], [4], [0], [1]], [[5], [6], [7], [3], [2, 4], [0, 1]], [[5, 6, 7], [3, 4], [2], [1], [0]]]]

theorem checked339 : fastSearch 3 8 [2, 5, 6, 3, 0, 7, 4, 1] = out339 := by decide +kernel

end MarkedDeterminantCoverage3
