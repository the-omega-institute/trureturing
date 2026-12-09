/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction26
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction26.checked520
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out520 : List Schedule := []

theorem checked520 : fastSearch 1 10 [5, 4, 1, 0, 7, 2, 6, 3] = out520 := by decide +kernel

theorem next521 : fastNext 1 [0, 1, 4, 5, 2, 7, 3, 6] = [[[0, 1, 4], [5], [2], [7], [3], [6]], [[0], [1], [4, 5], [2, 7], [3], [6]], [[0, 1, 4, 5], [2, 7], [3], [6]], [[0], [1], [4, 5], [2], [7], [3, 6]], [[0, 1, 4, 5], [2], [7], [3, 6]], [[0], [1], [4], [5], [2, 7], [3, 6]], [[0, 1, 4], [5], [2, 7], [3, 6]], [[0, 1], [4, 5], [2, 7], [3, 6]], [[0], [1, 4, 5], [2, 7], [3, 6]], [[0, 1, 4, 5], [2, 7], [3, 6]]] := by decide +kernel

def out522 : List Schedule := []

theorem checked522 : fastSearch 1 11 [4, 1, 0, 5, 2, 7, 3, 6] = out522 := by decide +kernel

theorem next523 : fastNext 1 [0, 1, 4, 2, 5, 3, 7, 6] = [[[0, 1, 4], [2], [5], [3], [7], [6]], [[0], [1], [4], [2, 5], [3, 7], [6]], [[0, 1, 4], [2, 5], [3, 7], [6]]] := by decide +kernel

def out524 : List Schedule := []

theorem checked524 : fastSearch 1 12 [4, 2, 1, 0, 5, 3, 7, 6] = out524 := by decide +kernel

def out525 : List Schedule := []

theorem checked525 : fastSearch 1 11 [4, 1, 0, 2, 3, 7, 5, 6] = out525 := by decide +kernel

def out526 : List Schedule := []

theorem checked526 : fastSearch 1 11 [0, 1, 4, 7, 3, 2, 5, 6] = out526 := by decide +kernel

def out527 : List Schedule := []

theorem checked527 : fastSearch 1 10 [1, 7, 4, 0, 3, 2, 5, 6] = out527 := by decide +kernel

def out528 : List Schedule := []

theorem checked528 : fastSearch 1 10 [1, 4, 0, 7, 3, 5, 2, 6] = out528 := by decide +kernel

def out529 : List Schedule := []

theorem checked529 : fastSearch 1 10 [1, 0, 7, 4, 3, 5, 2, 6] = out529 := by decide +kernel

def out530 : List Schedule := []

theorem checked530 : fastSearch 1 10 [1, 4, 0, 7, 3, 2, 6, 5] = out530 := by decide +kernel

def out531 : List Schedule := []

theorem checked531 : fastSearch 1 10 [1, 0, 7, 4, 3, 2, 6, 5] = out531 := by decide +kernel

def out532 : List Schedule := []

theorem checked532 : fastSearch 1 10 [1, 0, 4, 7, 3, 6, 5, 2] = out532 := by decide +kernel

def out533 : List Schedule := []

theorem checked533 : fastSearch 1 10 [1, 7, 4, 0, 3, 6, 5, 2] = out533 := by decide +kernel

theorem next534 : fastNext 1 [1, 0, 4, 7, 3, 2, 5, 6] = [[[1], [0, 4, 7], [3], [2], [5], [6]], [[1], [0, 4], [7], [3], [2, 5], [6]], [[1], [0], [4, 7], [3], [2, 5], [6]], [[1], [0, 4], [7], [3], [2], [5, 6]], [[1], [0], [4, 7], [3], [2], [5, 6]], [[1], [0], [4], [7], [3], [2, 5, 6]], [[1], [0, 4, 7], [3], [2, 5, 6]]] := by decide +kernel

def out535 : List Schedule := []

theorem checked535 : fastSearch 1 11 [0, 4, 1, 7, 3, 2, 5, 6] = out535 := by decide +kernel

def out536 : List Schedule := []

theorem checked536 : fastSearch 1 11 [4, 1, 0, 7, 3, 2, 5, 6] = out536 := by decide +kernel

def out537 : List Schedule := []

theorem checked537 : fastSearch 1 11 [0, 1, 4, 2, 7, 3, 6, 5] = out537 := by decide +kernel

def out538 : List Schedule := []

theorem checked538 : fastSearch 1 11 [4, 1, 0, 2, 7, 3, 6, 5] = out538 := by decide +kernel

def out539 : List Schedule := []

theorem checked539 : fastSearch 1 11 [4, 1, 0, 7, 3, 2, 6, 5] = out539 := by decide +kernel

end MarkedDeterminantCoverage1
