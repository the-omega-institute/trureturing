/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction21
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction21.checked420
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out420 : List Schedule := []

theorem checked420 : fastSearch 7 9 [4, 1, 6, 2, 0, 7, 5, 3] = out420 := by decide +kernel

def out421 : List Schedule := []

theorem checked421 : fastSearch 7 9 [4, 1, 2, 6, 7, 5, 3, 0] = out421 := by decide +kernel

def out422 : List Schedule := []

theorem checked422 : fastSearch 7 9 [1, 4, 6, 2, 7, 5, 3, 0] = out422 := by decide +kernel

def out423 : List Schedule := []

theorem checked423 : fastSearch 7 9 [4, 1, 6, 2, 7, 5, 3, 0] = out423 := by decide +kernel

theorem next424 : fastNext 7 [1, 4, 2, 6, 0, 3, 5, 7] = [[[1, 4], [2, 6], [0], [3], [5], [7]], [[1, 4], [2], [6], [0, 3], [5], [7]], [[1], [4], [2, 6], [0, 3], [5], [7]], [[1, 4], [2], [6], [0], [3, 5], [7]], [[1], [4], [2, 6], [0], [3, 5], [7]], [[1], [4], [2], [6], [0, 3, 5], [7]], [[1, 4], [2, 6], [0, 3, 5], [7]], [[1, 4], [2, 6], [0, 3], [5, 7]], [[1, 4], [2, 6], [0], [3, 5, 7]], [[1, 4], [2], [6], [0, 3, 5, 7]], [[1], [4], [2, 6], [0, 3, 5, 7]], [[1, 4], [2, 6], [0, 3, 5, 7]]] := by decide +kernel

def out425 : List Schedule := []

theorem checked425 : fastSearch 7 9 [4, 2, 1, 6, 0, 5, 3, 7] = out425 := by decide +kernel

def out426 : List Schedule := []

theorem checked426 : fastSearch 7 9 [2, 1, 6, 4, 0, 5, 3, 7] = out426 := by decide +kernel

def out427 : List Schedule := []

theorem checked427 : fastSearch 7 9 [1, 6, 4, 2, 0, 5, 3, 7] = out427 := by decide +kernel

def out428 : List Schedule := []

theorem checked428 : fastSearch 7 9 [2, 1, 4, 6, 5, 0, 3, 7] = out428 := by decide +kernel

def out429 : List Schedule := []

theorem checked429 : fastSearch 7 9 [1, 4, 2, 6, 5, 0, 3, 7] = out429 := by decide +kernel

def out430 : List Schedule := []

theorem checked430 : fastSearch 7 9 [1, 2, 6, 4, 5, 0, 3, 7] = out430 := by decide +kernel

def out431 : List Schedule := []

theorem checked431 : fastSearch 7 9 [4, 2, 1, 6, 0, 5, 7, 3] = out431 := by decide +kernel

def out432 : List Schedule := []

theorem checked432 : fastSearch 7 9 [1, 6, 4, 2, 0, 5, 7, 3] = out432 := by decide +kernel

def out433 : List Schedule := []

theorem checked433 : fastSearch 7 9 [6, 4, 2, 1, 0, 5, 7, 3] = out433 := by decide +kernel

def out434 : List Schedule := []

theorem checked434 : fastSearch 7 9 [2, 1, 6, 4, 5, 0, 7, 3] = out434 := by decide +kernel

def out435 : List Schedule := []

theorem checked435 : fastSearch 7 9 [6, 4, 2, 1, 5, 0, 7, 3] = out435 := by decide +kernel

theorem next436 : fastNext 7 [1, 2, 4, 6, 0, 5, 3, 7] = [[[1, 2, 4], [6], [0], [5], [3], [7]], [[1, 2], [4, 6], [0], [5], [3], [7]], [[1], [2, 4, 6], [0], [5], [3], [7]], [[1, 2], [4], [6], [0, 5], [3], [7]], [[1], [2, 4], [6], [0, 5], [3], [7]], [[1], [2], [4, 6], [0, 5], [3], [7]], [[1, 2, 4], [6], [0], [5], [3, 7]], [[1], [2, 4, 6], [0], [5], [3, 7]], [[1, 2, 4, 6], [0], [5], [3, 7]], [[1, 2], [4, 6], [0, 5], [3, 7]], [[1, 2, 4, 6], [0, 5], [3, 7]]] := by decide +kernel

def out437 : List Schedule := []

theorem checked437 : fastSearch 7 10 [4, 2, 1, 6, 0, 5, 3, 7] = out437 := by decide +kernel

def out438 : List Schedule := []

theorem checked438 : fastSearch 7 10 [4, 2, 1, 0, 6, 3, 7, 5] = out438 := by decide +kernel

def out439 : List Schedule := []

theorem checked439 : fastSearch 7 10 [4, 2, 1, 0, 6, 7, 5, 3] = out439 := by decide +kernel

end MarkedDeterminantCoverage7
