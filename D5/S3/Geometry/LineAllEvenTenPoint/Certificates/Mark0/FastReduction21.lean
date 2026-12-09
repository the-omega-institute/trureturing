/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction21
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction21.checked420
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out420 : List Schedule := []

theorem checked420 : fastSearch 0 10 [5, 3, 2, 0, 7, 1, 6, 4] = out420 := by decide +kernel

theorem next421 : fastNext 0 [0, 2, 3, 5, 1, 7, 4, 6] = [[[0], [2, 3, 5], [1], [7], [4], [6]], [[0], [2, 3], [5], [1, 7], [4], [6]], [[0], [2], [3, 5], [1, 7], [4], [6]], [[0, 2, 3, 5], [1, 7], [4], [6]], [[0], [2, 3], [5], [1], [7], [4, 6]], [[0], [2], [3, 5], [1], [7], [4, 6]], [[0, 2, 3, 5], [1], [7], [4, 6]], [[0], [2], [3], [5], [1, 7], [4, 6]], [[0, 2, 3], [5], [1, 7], [4, 6]], [[0, 2], [3, 5], [1, 7], [4, 6]], [[0], [2, 3, 5], [1, 7], [4, 6]], [[0, 2, 3, 5], [1, 7], [4, 6]]] := by decide +kernel

def out422 : List Schedule := []

theorem checked422 : fastSearch 0 11 [3, 2, 0, 5, 1, 7, 4, 6] = out422 := by decide +kernel

theorem next423 : fastNext 0 [0, 2, 3, 1, 5, 4, 7, 6] = [[[0], [2, 3], [1, 5], [4], [7], [6]], [[0], [2, 3], [1], [5], [4, 7], [6]], [[0], [2], [3], [1, 5], [4, 7], [6]], [[0, 2, 3], [1, 5], [4, 7], [6]]] := by decide +kernel

def out424 : List Schedule := []

theorem checked424 : fastSearch 0 10 [0, 5, 2, 4, 1, 3, 7, 6] = out424 := by decide +kernel

def out425 : List Schedule := []

theorem checked425 : fastSearch 0 10 [0, 5, 2, 1, 4, 7, 3, 6] = out425 := by decide +kernel

def out426 : List Schedule := []

theorem checked426 : fastSearch 0 10 [5, 2, 0, 4, 1, 7, 3, 6] = out426 := by decide +kernel

theorem next427 : fastNext 0 [0, 2, 5, 1, 4, 3, 7, 6] = [[[0], [2, 5], [1, 4], [3], [7], [6]], [[0], [2, 5], [1], [4], [3, 7], [6]], [[0], [2], [5], [1, 4], [3, 7], [6]], [[0, 2, 5], [1, 4], [3, 7], [6]]] := by decide +kernel

def out428 : List Schedule := []

theorem checked428 : fastSearch 0 10 [0, 5, 2, 3, 1, 7, 4, 6] = out428 := by decide +kernel

def out429 : List Schedule := []

theorem checked429 : fastSearch 0 10 [0, 5, 2, 1, 7, 3, 4, 6] = out429 := by decide +kernel

def out430 : List Schedule := []

theorem checked430 : fastSearch 0 10 [0, 2, 5, 7, 3, 1, 4, 6] = out430 := by decide +kernel

def out431 : List Schedule := []

theorem checked431 : fastSearch 0 10 [2, 0, 5, 7, 3, 1, 4, 6] = out431 := by decide +kernel

def out432 : List Schedule := []

theorem checked432 : fastSearch 0 10 [5, 2, 0, 7, 3, 1, 4, 6] = out432 := by decide +kernel

def out433 : List Schedule := []

theorem checked433 : fastSearch 0 10 [0, 2, 5, 1, 7, 3, 6, 4] = out433 := by decide +kernel

def out434 : List Schedule := []

theorem checked434 : fastSearch 0 10 [5, 2, 0, 1, 7, 3, 6, 4] = out434 := by decide +kernel

def out435 : List Schedule := []

theorem checked435 : fastSearch 0 10 [0, 5, 2, 7, 3, 1, 6, 4] = out435 := by decide +kernel

def out436 : List Schedule := []

theorem checked436 : fastSearch 0 10 [5, 2, 0, 7, 3, 1, 6, 4] = out436 := by decide +kernel

theorem next437 : fastNext 0 [0, 2, 5, 1, 3, 7, 4, 6] = [[[0], [2, 5], [1, 3], [7], [4], [6]], [[0], [2, 5], [1], [3, 7], [4], [6]], [[0], [2], [5], [1, 3, 7], [4], [6]], [[0, 2], [5], [1, 3, 7], [4], [6]], [[0, 2, 5], [1, 3, 7], [4], [6]], [[0], [2, 5], [1], [3], [7], [4, 6]], [[0], [2], [5], [1, 3], [7], [4, 6]], [[0, 2, 5], [1, 3], [7], [4, 6]], [[0], [2], [5], [1], [3, 7], [4, 6]], [[0, 2, 5], [1], [3, 7], [4, 6]], [[0], [2, 5], [1, 3, 7], [4, 6]], [[0, 2, 5], [1, 3, 7], [4, 6]]] := by decide +kernel

def out438 : List Schedule := []

theorem checked438 : fastSearch 0 11 [0, 2, 1, 5, 7, 4, 3, 6] = out438 := by decide +kernel

def out439 : List Schedule := []

theorem checked439 : fastSearch 0 11 [2, 0, 1, 5, 7, 4, 3, 6] = out439 := by decide +kernel

end MarkedDeterminantCoverage0
