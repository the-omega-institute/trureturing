/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction21
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction21.checked420
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out420 : List Schedule := []

theorem checked420 : fastSearch 5 11 [1, 2, 0, 3, 7, 5, 6, 4] = out420 := by decide +kernel

def out421 : List Schedule := []

theorem checked421 : fastSearch 5 11 [1, 0, 3, 2, 7, 5, 6, 4] = out421 := by decide +kernel

def out422 : List Schedule := []

theorem checked422 : fastSearch 5 11 [1, 0, 2, 7, 3, 5, 6, 4] = out422 := by decide +kernel

theorem next423 : fastNext 5 [1, 0, 2, 3, 7, 5, 4, 6] = [[[1], [0, 2, 3], [7], [5], [4], [6]], [[1], [0, 2], [3, 7], [5], [4], [6]], [[1], [0], [2, 3, 7], [5], [4], [6]], [[1], [0, 2], [3], [7], [5], [4, 6]], [[1], [0], [2, 3], [7], [5], [4, 6]], [[1], [0], [2], [3, 7], [5], [4, 6]]] := by decide +kernel

def out424 : List Schedule := []

theorem checked424 : fastSearch 5 12 [1, 3, 2, 0, 7, 5, 4, 6] = out424 := by decide +kernel

def out425 : List Schedule := []

theorem checked425 : fastSearch 5 12 [1, 2, 0, 7, 5, 4, 3, 6] = out425 := by decide +kernel

def out426 : List Schedule := []

theorem checked426 : fastSearch 5 12 [1, 0, 7, 5, 4, 3, 2, 6] = out426 := by decide +kernel

def out427 : List Schedule := []

theorem checked427 : fastSearch 5 12 [1, 7, 5, 4, 3, 2, 0, 6] = out427 := by decide +kernel

theorem next428 : fastNext 5 [1, 0, 2, 3, 4, 5, 7, 6] = [[[1], [0, 2, 3], [4], [5], [7], [6]], [[1], [0, 2], [3, 4], [5], [7], [6]], [[1], [0], [2, 3, 4], [5], [7], [6]], [[1], [0, 2, 3], [4, 5], [7], [6]], [[1], [0, 2, 3, 4, 5], [7], [6]], [[1], [0, 2, 3], [4], [5, 7], [6]], [[1], [0], [2, 3, 4], [5, 7], [6]], [[1], [0, 2, 3, 4], [5, 7], [6]], [[1], [0], [2], [3], [4, 5, 7], [6]], [[1], [0, 2, 3], [4, 5, 7], [6]], [[1], [0, 2], [3, 4, 5, 7], [6]], [[1], [0], [2, 3, 4, 5, 7], [6]], [[1], [0, 2, 3, 4, 5, 7], [6]]] := by decide +kernel

def out429 : List Schedule := []

theorem checked429 : fastSearch 5 10 [3, 2, 4, 0, 1, 5, 7, 6] = out429 := by decide +kernel

def out430 : List Schedule := []

theorem checked430 : fastSearch 5 9 [3, 2, 4, 0, 7, 5, 1, 6] = out430 := by decide +kernel

def out431 : List Schedule := []

theorem checked431 : fastSearch 5 9 [3, 2, 0, 7, 4, 5, 1, 6] = out431 := by decide +kernel

def out432 : List Schedule := []

theorem checked432 : fastSearch 5 9 [2, 3, 7, 4, 0, 5, 1, 6] = out432 := by decide +kernel

def out433 : List Schedule := []

theorem checked433 : fastSearch 5 9 [3, 2, 0, 4, 7, 5, 6, 1] = out433 := by decide +kernel

def out434 : List Schedule := []

theorem checked434 : fastSearch 5 9 [2, 3, 4, 0, 7, 5, 6, 1] = out434 := by decide +kernel

def out435 : List Schedule := []

theorem checked435 : fastSearch 5 9 [2, 3, 0, 7, 4, 5, 6, 1] = out435 := by decide +kernel

def out436 : List Schedule := []

theorem checked436 : fastSearch 5 9 [3, 2, 7, 4, 0, 5, 6, 1] = out436 := by decide +kernel

theorem next437 : fastNext 5 [2, 3, 0, 4, 7, 5, 1, 6] = [[[2, 3], [0, 4], [7], [5], [1], [6]], [[2, 3], [0], [4, 7], [5], [1], [6]], [[2], [3], [0, 4, 7], [5], [1], [6]], [[2, 3], [0], [4], [7], [5], [1, 6]], [[2], [3], [0, 4], [7], [5], [1, 6]], [[2], [3], [0], [4, 7], [5], [1, 6]], [[2, 3], [0, 4, 7], [5], [1, 6]]] := by decide +kernel

def out438 : List Schedule := []

theorem checked438 : fastSearch 5 10 [3, 2, 4, 0, 7, 5, 1, 6] = out438 := by decide +kernel

theorem next439 : fastNext 5 [2, 3, 0, 4, 1, 5, 7, 6] = [[[2, 3], [0, 4], [1], [5], [7], [6]], [[2], [3], [0], [4], [1, 5, 7], [6]], [[2, 3], [0, 4], [1, 5, 7], [6]]] := by decide +kernel

end MarkedDeterminantCoverage5
