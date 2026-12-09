/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction26
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction26.checked520
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out520 : List Schedule := []

theorem checked520 : fastSearch 5 11 [0, 2, 1, 4, 7, 5, 6, 3] = out520 := by decide +kernel

def out521 : List Schedule := []

theorem checked521 : fastSearch 5 11 [0, 1, 4, 2, 7, 5, 6, 3] = out521 := by decide +kernel

def out522 : List Schedule := []

theorem checked522 : fastSearch 5 11 [0, 1, 2, 7, 4, 5, 6, 3] = out522 := by decide +kernel

def out523 : List Schedule := []

theorem checked523 : fastSearch 5 11 [2, 1, 0, 7, 4, 5, 6, 3] = out523 := by decide +kernel

def out524 : List Schedule := []

theorem checked524 : fastSearch 5 11 [1, 0, 7, 4, 2, 5, 6, 3] = out524 := by decide +kernel

theorem next525 : fastNext 5 [0, 1, 2, 4, 7, 5, 3, 6] = [[[0, 1, 2], [4], [7], [5], [3], [6]], [[0, 1], [2, 4], [7], [5], [3], [6]], [[0], [1, 2, 4], [7], [5], [3], [6]], [[0, 1], [2], [4, 7], [5], [3], [6]], [[0], [1, 2], [4, 7], [5], [3], [6]], [[0], [1], [2, 4, 7], [5], [3], [6]], [[0, 1, 2, 4, 7], [5], [3], [6]], [[0, 1], [2], [4], [7], [5], [3, 6]], [[0], [1, 2], [4], [7], [5], [3, 6]], [[0], [1], [2, 4], [7], [5], [3, 6]], [[0], [1], [2], [4, 7], [5], [3, 6]], [[0, 1, 2], [4, 7], [5], [3, 6]], [[0, 1], [2, 4, 7], [5], [3, 6]]] := by decide +kernel

def out526 : List Schedule := []

theorem checked526 : fastSearch 5 12 [2, 1, 0, 4, 7, 5, 3, 6] = out526 := by decide +kernel

def out527 : List Schedule := []

theorem checked527 : fastSearch 5 11 [1, 4, 0, 7, 2, 5, 3, 6] = out527 := by decide +kernel

def out528 : List Schedule := []

theorem checked528 : fastSearch 5 11 [1, 4, 0, 2, 7, 5, 6, 3] = out528 := by decide +kernel

def out529 : List Schedule := []

theorem checked529 : fastSearch 5 11 [1, 0, 4, 7, 2, 5, 6, 3] = out529 := by decide +kernel

theorem next530 : fastNext 5 [1, 0, 4, 2, 7, 5, 3, 6] = [[[1], [0, 4], [2, 7], [5], [3], [6]], [[1], [0, 4], [2], [7], [5], [3, 6]], [[1], [0], [4], [2, 7], [5], [3, 6]]] := by decide +kernel

def out531 : List Schedule := []

theorem checked531 : fastSearch 5 12 [0, 4, 2, 1, 7, 5, 3, 6] = out531 := by decide +kernel

def out532 : List Schedule := []

theorem checked532 : fastSearch 5 12 [4, 2, 1, 0, 7, 5, 3, 6] = out532 := by decide +kernel

theorem next533 : fastNext 5 [0, 1, 2, 4, 3, 5, 7, 6] = [[[0, 1, 2], [4], [3], [5], [7], [6]], [[0, 1], [2, 4], [3], [5], [7], [6]], [[0], [1, 2, 4], [3], [5], [7], [6]], [[0, 1, 2], [4], [3, 5], [7], [6]], [[0], [1, 2, 4], [3, 5], [7], [6]], [[0, 1, 2, 4], [3, 5], [7], [6]], [[0, 1, 2], [4], [3], [5, 7], [6]], [[0], [1, 2, 4], [3], [5, 7], [6]], [[0, 1, 2, 4], [3], [5, 7], [6]], [[0], [1], [2], [4], [3, 5, 7], [6]], [[0, 1, 2], [4], [3, 5, 7], [6]], [[0, 1], [2, 4], [3, 5, 7], [6]], [[0], [1, 2, 4], [3, 5, 7], [6]], [[0, 1, 2, 4], [3, 5, 7], [6]]] := by decide +kernel

def out534 : List Schedule := []

theorem checked534 : fastSearch 5 13 [2, 1, 0, 4, 3, 5, 7, 6] = out534 := by decide +kernel

def out535 : List Schedule := []

theorem checked535 : fastSearch 5 13 [1, 0, 4, 3, 2, 5, 7, 6] = out535 := by decide +kernel

def out536 : List Schedule := []

theorem checked536 : fastSearch 5 11 [3, 1, 2, 0, 5, 7, 4, 6] = out536 := by decide +kernel

def out537 : List Schedule := []

theorem checked537 : fastSearch 5 11 [1, 3, 0, 7, 5, 2, 4, 6] = out537 := by decide +kernel

def out538 : List Schedule := []

theorem checked538 : fastSearch 5 11 [3, 1, 7, 5, 2, 0, 4, 6] = out538 := by decide +kernel

def out539 : List Schedule := []

theorem checked539 : fastSearch 5 11 [3, 1, 0, 2, 5, 7, 6, 4] = out539 := by decide +kernel

end MarkedDeterminantCoverage5
