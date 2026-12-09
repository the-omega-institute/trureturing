/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction26
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction26.checked520
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out520 : List Schedule := []

theorem checked520 : fastSearch 7 10 [2, 4, 6, 3, 1, 0, 7, 5] = out520 := by decide +kernel

def out521 : List Schedule := []

theorem checked521 : fastSearch 7 10 [4, 2, 6, 3, 1, 0, 7, 5] = out521 := by decide +kernel

theorem next522 : fastNext 7 [2, 4, 0, 1, 3, 6, 5, 7] = [[[2, 4], [0, 1], [3], [6], [5], [7]], [[2, 4], [0], [1, 3], [6], [5], [7]], [[2], [4], [0, 1, 3], [6], [5], [7]], [[2, 4], [0], [1], [3, 6], [5], [7]], [[2], [4], [0, 1], [3, 6], [5], [7]], [[2], [4], [0], [1, 3, 6], [5], [7]], [[2], [4], [0, 1, 3], [6], [5, 7]], [[2, 4], [0, 1], [3, 6], [5, 7]], [[2], [4], [0], [1, 3, 6], [5, 7]], [[2], [4], [0, 1, 3, 6], [5, 7]], [[2, 4], [0, 1, 3, 6], [5, 7]]] := by decide +kernel

def out523 : List Schedule := []

theorem checked523 : fastSearch 7 9 [4, 2, 3, 0, 6, 1, 5, 7] = out523 := by decide +kernel

def out524 : List Schedule := []

theorem checked524 : fastSearch 7 9 [4, 2, 0, 6, 3, 1, 5, 7] = out524 := by decide +kernel

def out525 : List Schedule := []

theorem checked525 : fastSearch 7 9 [2, 4, 6, 3, 0, 1, 5, 7] = out525 := by decide +kernel

def out526 : List Schedule := []

theorem checked526 : fastSearch 7 9 [4, 2, 0, 3, 6, 5, 1, 7] = out526 := by decide +kernel

def out527 : List Schedule := []

theorem checked527 : fastSearch 7 9 [2, 4, 3, 0, 6, 5, 1, 7] = out527 := by decide +kernel

def out528 : List Schedule := []

theorem checked528 : fastSearch 7 9 [2, 4, 0, 6, 3, 5, 1, 7] = out528 := by decide +kernel

def out529 : List Schedule := []

theorem checked529 : fastSearch 7 9 [4, 2, 6, 3, 0, 5, 1, 7] = out529 := by decide +kernel

def out530 : List Schedule := []

theorem checked530 : fastSearch 7 9 [2, 4, 6, 3, 0, 1, 7, 5] = out530 := by decide +kernel

def out531 : List Schedule := []

theorem checked531 : fastSearch 7 9 [4, 2, 3, 0, 6, 7, 5, 1] = out531 := by decide +kernel

def out532 : List Schedule := []

theorem checked532 : fastSearch 7 9 [4, 2, 0, 6, 3, 7, 5, 1] = out532 := by decide +kernel

def out533 : List Schedule := []

theorem checked533 : fastSearch 7 9 [2, 4, 6, 3, 0, 7, 5, 1] = out533 := by decide +kernel

def out534 : List Schedule := []

theorem checked534 : fastSearch 7 9 [4, 2, 6, 3, 0, 7, 5, 1] = out534 := by decide +kernel

theorem next535 : fastNext 7 [2, 4, 0, 3, 6, 1, 5, 7] = [[[2, 4], [0, 3], [6], [1], [5], [7]], [[2, 4], [0], [3, 6], [1], [5], [7]], [[2], [4], [0, 3, 6], [1], [5], [7]], [[2, 4], [0], [3], [6], [1, 5], [7]], [[2], [4], [0, 3], [6], [1, 5], [7]], [[2], [4], [0], [3, 6], [1, 5], [7]], [[2, 4], [0, 3, 6], [1, 5], [7]], [[2], [4], [0, 3, 6], [1], [5, 7]], [[2, 4], [0, 3], [6], [1, 5, 7]], [[2, 4], [0], [3, 6], [1, 5, 7]], [[2], [4], [0, 3, 6], [1, 5, 7]], [[2, 4], [0, 3, 6], [1, 5, 7]]] := by decide +kernel

theorem next536 : fastNext 7 [2, 0, 4, 3, 1, 6, 5, 7] = [[[2], [0, 4], [3], [1, 6], [5], [7]]] := by decide +kernel

def out537 : List Schedule := []

theorem checked537 : fastSearch 7 11 [2, 0, 4, 1, 6, 5, 3, 7] = out537 := by decide +kernel

def out538 : List Schedule := []

theorem checked538 : fastSearch 7 11 [2, 0, 4, 5, 3, 1, 7, 6] = out538 := by decide +kernel

def out539 : List Schedule := []

theorem checked539 : fastSearch 7 11 [2, 4, 0, 3, 1, 7, 6, 5] = out539 := by decide +kernel

end MarkedDeterminantCoverage7
