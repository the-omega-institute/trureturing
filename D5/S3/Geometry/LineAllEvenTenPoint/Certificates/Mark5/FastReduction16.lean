/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction16
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction16.checked320
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out320 : List Schedule := []

theorem checked320 : fastSearch 5 11 [2, 4, 1, 3, 6, 0, 7, 5] = out320 := by decide +kernel

def out321 : List Schedule := []

theorem checked321 : fastSearch 5 11 [2, 4, 1, 3, 0, 7, 6, 5] = out321 := by decide +kernel

def out322 : List Schedule := []

theorem checked322 : fastSearch 5 11 [2, 1, 4, 3, 7, 6, 0, 5] = out322 := by decide +kernel

theorem next323 : fastNext 5 [2, 1, 4, 3, 0, 6, 7, 5] = [[[2], [1, 4], [3], [0, 6], [7], [5]], [[2], [1, 4], [3], [0], [6, 7], [5]], [[2], [1], [4], [3], [0, 6, 7], [5]]] := by decide +kernel

def out324 : List Schedule := []

theorem checked324 : fastSearch 5 12 [2, 1, 0, 6, 4, 3, 7, 5] = out324 := by decide +kernel

def out325 : List Schedule := []

theorem checked325 : fastSearch 5 12 [2, 1, 6, 4, 3, 0, 7, 5] = out325 := by decide +kernel

theorem next326 : fastNext 5 [2, 1, 0, 3, 4, 6, 5, 7] = [[[2], [1], [0, 3, 4], [6], [5], [7]], [[2], [1], [0, 3], [4, 6], [5], [7]], [[2], [1], [0], [3, 4, 6], [5], [7]], [[2], [1], [0, 3, 4], [6], [5, 7]], [[2], [1], [0], [3, 4, 6], [5, 7]], [[2], [1], [0, 3, 4, 6], [5, 7]]] := by decide +kernel

def out327 : List Schedule := []

theorem checked327 : fastSearch 5 11 [3, 2, 0, 4, 6, 1, 5, 7] = out327 := by decide +kernel

def out328 : List Schedule := []

theorem checked328 : fastSearch 5 11 [3, 0, 4, 2, 6, 1, 5, 7] = out328 := by decide +kernel

def out329 : List Schedule := []

theorem checked329 : fastSearch 5 11 [3, 4, 2, 0, 1, 6, 7, 5] = out329 := by decide +kernel

theorem next330 : fastNext 5 [3, 0, 2, 4, 1, 6, 5, 7] = [[[3], [0, 2, 4], [1], [6], [5], [7]], [[3], [0, 2], [4], [1, 6], [5], [7]], [[3], [0], [2, 4], [1, 6], [5], [7]], [[3], [0, 2, 4], [1], [6], [5, 7]]] := by decide +kernel

def out331 : List Schedule := []

theorem checked331 : fastSearch 5 12 [3, 0, 2, 1, 6, 4, 5, 7] = out331 := by decide +kernel

def out332 : List Schedule := []

theorem checked332 : fastSearch 5 12 [0, 3, 2, 6, 4, 1, 5, 7] = out332 := by decide +kernel

def out333 : List Schedule := []

theorem checked333 : fastSearch 5 11 [3, 0, 6, 2, 4, 1, 7, 5] = out333 := by decide +kernel

def out334 : List Schedule := []

theorem checked334 : fastSearch 5 11 [3, 0, 2, 6, 4, 7, 1, 5] = out334 := by decide +kernel

def out335 : List Schedule := []

theorem checked335 : fastSearch 5 11 [0, 3, 6, 2, 4, 7, 1, 5] = out335 := by decide +kernel

theorem next336 : fastNext 5 [0, 3, 2, 6, 4, 1, 7, 5] = [[[0, 3], [2, 6], [4], [1], [7], [5]], [[0, 3], [2], [6], [4], [1, 7], [5]], [[0], [3], [2, 6], [4], [1, 7], [5]]] := by decide +kernel

theorem next337 : fastNext 5 [0, 3, 2, 1, 4, 6, 5, 7] = [[[0, 3], [2], [1, 4], [6], [5], [7]], [[0, 3], [2], [1], [4, 6], [5], [7]], [[0], [3], [2], [1, 4, 6], [5], [7]], [[0], [3], [2], [1, 4, 6], [5, 7]]] := by decide +kernel

def out338 : List Schedule := []

theorem checked338 : fastSearch 5 13 [3, 2, 1, 0, 4, 6, 5, 7] = out338 := by decide +kernel

def out339 : List Schedule := []

theorem checked339 : fastSearch 5 12 [1, 0, 4, 3, 6, 2, 5, 7] = out339 := by decide +kernel

end MarkedDeterminantCoverage5
