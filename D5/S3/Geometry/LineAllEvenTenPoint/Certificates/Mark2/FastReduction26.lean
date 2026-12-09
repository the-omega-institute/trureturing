/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction26
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction26.checked520
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out520 : List Schedule := []

theorem checked520 : fastSearch 2 10 [0, 5, 2, 7, 3, 1, 4, 6] = out520 := by decide +kernel

def out521 : List Schedule := []

theorem checked521 : fastSearch 2 10 [5, 0, 2, 1, 3, 7, 6, 4] = out521 := by decide +kernel

def out522 : List Schedule := []

theorem checked522 : fastSearch 2 10 [0, 5, 2, 3, 1, 7, 6, 4] = out522 := by decide +kernel

def out523 : List Schedule := []

theorem checked523 : fastSearch 2 10 [0, 5, 2, 1, 7, 3, 6, 4] = out523 := by decide +kernel

def out524 : List Schedule := []

theorem checked524 : fastSearch 2 10 [5, 0, 2, 7, 3, 1, 6, 4] = out524 := by decide +kernel

theorem next525 : fastNext 2 [0, 5, 2, 1, 3, 7, 4, 6] = [[[0, 5], [2], [1, 3], [7], [4], [6]], [[0, 5], [2], [1], [3, 7], [4], [6]], [[0], [5], [2], [1, 3, 7], [4], [6]], [[0, 5], [2], [1], [3], [7], [4, 6]], [[0], [5], [2], [1, 3], [7], [4, 6]], [[0], [5], [2], [1], [3, 7], [4, 6]], [[0, 5], [2], [1, 3, 7], [4, 6]]] := by decide +kernel

def out526 : List Schedule := []

theorem checked526 : fastSearch 2 9 [5, 1, 2, 7, 0, 3, 4, 6] = out526 := by decide +kernel

def out527 : List Schedule := []

theorem checked527 : fastSearch 2 9 [5, 1, 2, 0, 7, 4, 3, 6] = out527 := by decide +kernel

def out528 : List Schedule := []

theorem checked528 : fastSearch 2 9 [1, 5, 2, 7, 0, 4, 3, 6] = out528 := by decide +kernel

def out529 : List Schedule := []

theorem checked529 : fastSearch 2 9 [5, 1, 2, 0, 7, 3, 6, 4] = out529 := by decide +kernel

def out530 : List Schedule := [[[[1], [5], [2, 7], [0, 3, 6], [4]], [[1, 5, 7], [2, 6], [3], [0], [4]], [[7], [5], [1, 6], [2], [3], [0, 4]], [[7], [5, 6], [1, 2, 3, 4], [0]]]]

theorem checked530 : fastSearch 2 9 [1, 5, 2, 7, 0, 3, 6, 4] = out530 := by decide +kernel

def out531 : List Schedule := []

theorem checked531 : fastSearch 2 9 [1, 5, 2, 0, 7, 6, 4, 3] = out531 := by decide +kernel

def out532 : List Schedule := []

theorem checked532 : fastSearch 2 9 [5, 1, 2, 7, 0, 6, 4, 3] = out532 := by decide +kernel

theorem next533 : fastNext 2 [1, 5, 2, 0, 7, 3, 4, 6] = [[[1, 5], [2], [0, 7], [3], [4], [6]], [[1, 5], [2], [0], [7], [3, 4], [6]], [[1], [5], [2], [0, 7], [3, 4], [6]], [[1, 5], [2], [0], [7], [3], [4, 6]], [[1], [5], [2], [0, 7], [3], [4, 6]], [[1], [5], [2], [0], [7], [3, 4, 6]], [[1, 5], [2], [0, 7], [3, 4, 6]]] := by decide +kernel

def out534 : List Schedule := []

theorem checked534 : fastSearch 2 10 [1, 0, 2, 7, 5, 4, 3, 6] = out534 := by decide +kernel

def out535 : List Schedule := []

theorem checked535 : fastSearch 2 10 [1, 7, 5, 2, 0, 4, 3, 6] = out535 := by decide +kernel

def out536 : List Schedule := []

theorem checked536 : fastSearch 2 10 [1, 0, 2, 7, 5, 3, 6, 4] = out536 := by decide +kernel

def out537 : List Schedule := []

theorem checked537 : fastSearch 2 10 [1, 7, 5, 2, 0, 3, 6, 4] = out537 := by decide +kernel

def out538 : List Schedule := []

theorem checked538 : fastSearch 2 10 [1, 0, 2, 5, 7, 6, 4, 3] = out538 := by decide +kernel

def out539 : List Schedule := []

theorem checked539 : fastSearch 2 10 [1, 2, 0, 5, 7, 6, 4, 3] = out539 := by decide +kernel

end MarkedDeterminantCoverage2
