/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction21
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction21.checked420
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out420 : List Schedule := []

theorem checked420 : fastSearch 2 11 [1, 3, 2, 0, 7, 5, 4, 6] = out420 := by decide +kernel

theorem next421 : fastNext 2 [1, 3, 2, 0, 4, 5, 7, 6] = [[[1, 3], [2], [0, 4], [5], [7], [6]], [[1, 3], [2], [0], [4, 5], [7], [6]], [[1], [3], [2], [0, 4, 5], [7], [6]], [[1, 3], [2], [0], [4], [5, 7], [6]], [[1], [3], [2], [0, 4], [5, 7], [6]], [[1], [3], [2], [0], [4, 5, 7], [6]]] := by decide +kernel

def out422 : List Schedule := []

theorem checked422 : fastSearch 2 12 [1, 2, 0, 5, 4, 3, 7, 6] = out422 := by decide +kernel

def out423 : List Schedule := []

theorem checked423 : fastSearch 2 12 [1, 5, 4, 3, 2, 0, 7, 6] = out423 := by decide +kernel

def out424 : List Schedule := []

theorem checked424 : fastSearch 2 10 [4, 1, 2, 3, 0, 7, 5, 6] = out424 := by decide +kernel

def out425 : List Schedule := []

theorem checked425 : fastSearch 2 10 [4, 1, 2, 0, 7, 3, 5, 6] = out425 := by decide +kernel

def out426 : List Schedule := []

theorem checked426 : fastSearch 2 10 [1, 4, 2, 7, 3, 0, 5, 6] = out426 := by decide +kernel

def out427 : List Schedule := []

theorem checked427 : fastSearch 2 10 [4, 1, 2, 0, 3, 7, 6, 5] = out427 := by decide +kernel

def out428 : List Schedule := []

theorem checked428 : fastSearch 2 10 [1, 4, 2, 3, 0, 7, 6, 5] = out428 := by decide +kernel

def out429 : List Schedule := []

theorem checked429 : fastSearch 2 10 [1, 4, 2, 0, 7, 3, 6, 5] = out429 := by decide +kernel

def out430 : List Schedule := []

theorem checked430 : fastSearch 2 10 [4, 1, 2, 7, 3, 0, 6, 5] = out430 := by decide +kernel

theorem next431 : fastNext 2 [1, 4, 2, 0, 3, 7, 5, 6] = [[[1, 4], [2], [0, 3], [7], [5], [6]], [[1, 4], [2], [0], [3, 7], [5], [6]], [[1], [4], [2], [0, 3, 7], [5], [6]], [[1, 4], [2], [0], [3], [7], [5, 6]], [[1], [4], [2], [0, 3], [7], [5, 6]], [[1], [4], [2], [0], [3, 7], [5, 6]], [[1, 4], [2], [0, 3, 7], [5, 6]]] := by decide +kernel

def out432 : List Schedule := []

theorem checked432 : fastSearch 2 11 [1, 0, 2, 4, 7, 3, 6, 5] = out432 := by decide +kernel

def out433 : List Schedule := []

theorem checked433 : fastSearch 2 11 [1, 4, 2, 0, 7, 3, 6, 5] = out433 := by decide +kernel

theorem next434 : fastNext 2 [1, 0, 2, 4, 3, 7, 5, 6] = [[[1], [0, 2, 4], [3], [7], [5], [6]], [[1], [0], [2], [4], [3, 7], [5, 6]], [[1], [0, 2, 4], [3, 7], [5, 6]]] := by decide +kernel

def out435 : List Schedule := []

theorem checked435 : fastSearch 2 12 [1, 4, 3, 2, 0, 7, 5, 6] = out435 := by decide +kernel

def out436 : List Schedule := []

theorem checked436 : fastSearch 2 12 [1, 0, 2, 3, 7, 5, 4, 6] = out436 := by decide +kernel

def out437 : List Schedule := []

theorem checked437 : fastSearch 2 11 [1, 2, 7, 3, 0, 5, 4, 6] = out437 := by decide +kernel

def out438 : List Schedule := []

theorem checked438 : fastSearch 2 11 [2, 1, 7, 3, 0, 5, 4, 6] = out438 := by decide +kernel

def out439 : List Schedule := []

theorem checked439 : fastSearch 2 11 [1, 2, 3, 0, 7, 5, 6, 4] = out439 := by decide +kernel

end MarkedDeterminantCoverage2
