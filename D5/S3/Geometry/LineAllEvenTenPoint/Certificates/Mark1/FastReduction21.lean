/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction21
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction21.checked420
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out420 : List Schedule := []

theorem checked420 : fastSearch 1 10 [1, 2, 6, 5, 0, 4, 3, 7] = out420 := by decide +kernel

def out421 : List Schedule := []

theorem checked421 : fastSearch 1 10 [6, 2, 1, 5, 0, 4, 3, 7] = out421 := by decide +kernel

def out422 : List Schedule := []

theorem checked422 : fastSearch 1 10 [1, 6, 2, 0, 5, 3, 7, 4] = out422 := by decide +kernel

def out423 : List Schedule := []

theorem checked423 : fastSearch 1 10 [1, 2, 6, 5, 0, 3, 7, 4] = out423 := by decide +kernel

def out424 : List Schedule := []

theorem checked424 : fastSearch 1 10 [6, 2, 1, 5, 0, 3, 7, 4] = out424 := by decide +kernel

def out425 : List Schedule := []

theorem checked425 : fastSearch 1 10 [1, 2, 6, 0, 5, 7, 4, 3] = out425 := by decide +kernel

def out426 : List Schedule := []

theorem checked426 : fastSearch 1 10 [2, 1, 6, 0, 5, 7, 4, 3] = out426 := by decide +kernel

def out427 : List Schedule := []

theorem checked427 : fastSearch 1 10 [6, 2, 1, 0, 5, 7, 4, 3] = out427 := by decide +kernel

def out428 : List Schedule := []

theorem checked428 : fastSearch 1 10 [1, 6, 2, 5, 0, 7, 4, 3] = out428 := by decide +kernel

def out429 : List Schedule := []

theorem checked429 : fastSearch 1 10 [6, 2, 1, 5, 0, 7, 4, 3] = out429 := by decide +kernel

theorem next430 : fastNext 1 [1, 2, 6, 0, 5, 3, 4, 7] = [[[1], [2, 6], [0, 5], [3], [4], [7]], [[1], [2, 6], [0], [5], [3, 4], [7]], [[1], [2], [6], [0, 5], [3, 4], [7]], [[1, 2, 6], [0, 5], [3, 4], [7]], [[1], [2, 6], [0], [5], [3], [4, 7]], [[1], [2], [6], [0, 5], [3], [4, 7]], [[1, 2, 6], [0, 5], [3], [4, 7]], [[1], [2], [6], [0], [5], [3, 4, 7]], [[1, 2], [6], [0], [5], [3, 4, 7]], [[1, 2, 6], [0], [5], [3, 4, 7]], [[1], [2, 6], [0, 5], [3, 4, 7]], [[1, 2, 6], [0, 5], [3, 4, 7]]] := by decide +kernel

def out431 : List Schedule := []

theorem checked431 : fastSearch 1 11 [1, 2, 6, 0, 3, 5, 7, 4] = out431 := by decide +kernel

def out432 : List Schedule := []

theorem checked432 : fastSearch 1 11 [1, 2, 0, 6, 5, 3, 7, 4] = out432 := by decide +kernel

def out433 : List Schedule := []

theorem checked433 : fastSearch 1 11 [2, 1, 6, 0, 5, 3, 7, 4] = out433 := by decide +kernel

theorem next434 : fastNext 1 [1, 2, 0, 6, 3, 5, 4, 7] = [[[1], [2], [0, 6], [3, 5], [4], [7]], [[1], [2], [0, 6], [3], [5], [4, 7]], [[1], [2], [0], [6], [3, 5], [4, 7]], [[1, 2], [0, 6], [3, 5], [4, 7]]] := by decide +kernel

def out435 : List Schedule := []

theorem checked435 : fastSearch 1 11 [1, 2, 6, 3, 0, 5, 7, 4] = out435 := by decide +kernel

def out436 : List Schedule := []

theorem checked436 : fastSearch 1 11 [2, 1, 6, 3, 0, 5, 7, 4] = out436 := by decide +kernel

def out437 : List Schedule := []

theorem checked437 : fastSearch 1 11 [1, 2, 3, 0, 6, 7, 5, 4] = out437 := by decide +kernel

def out438 : List Schedule := []

theorem checked438 : fastSearch 1 11 [1, 2, 0, 6, 3, 7, 5, 4] = out438 := by decide +kernel

theorem next439 : fastNext 1 [1, 2, 0, 3, 6, 5, 7, 4] = [[[1], [2], [0, 3, 6], [5], [7], [4]], [[1, 2], [0, 3, 6], [5], [7], [4]], [[1], [2], [0, 3], [6], [5, 7], [4]], [[1], [2], [0], [3, 6], [5, 7], [4]]] := by decide +kernel

end MarkedDeterminantCoverage1
