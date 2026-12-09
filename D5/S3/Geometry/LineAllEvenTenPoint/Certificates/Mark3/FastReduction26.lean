/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction26
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction26.checked520
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out520 : List Schedule := []

theorem checked520 : fastSearch 3 9 [2, 1, 6, 3, 0, 7, 5, 4] = out520 := by decide +kernel

def out521 : List Schedule := []

theorem checked521 : fastSearch 3 9 [1, 6, 2, 3, 0, 7, 5, 4] = out521 := by decide +kernel

def out522 : List Schedule := []

theorem checked522 : fastSearch 3 9 [1, 2, 6, 3, 7, 0, 5, 4] = out522 := by decide +kernel

def out523 : List Schedule := []

theorem checked523 : fastSearch 3 9 [6, 2, 1, 3, 7, 0, 5, 4] = out523 := by decide +kernel

theorem next524 : fastNext 3 [1, 2, 6, 3, 0, 7, 4, 5] = [[[1, 2, 6], [3], [0], [7], [4], [5]], [[1, 2], [6], [3], [0, 7], [4], [5]], [[1], [2, 6], [3], [0, 7], [4], [5]], [[1, 2], [6], [3], [0], [7], [4, 5]], [[1], [2, 6], [3], [0], [7], [4, 5]], [[1], [2], [6], [3], [0, 7], [4, 5]], [[1, 2, 6], [3], [0, 7], [4, 5]]] := by decide +kernel

def out525 : List Schedule := []

theorem checked525 : fastSearch 3 10 [2, 1, 0, 3, 7, 6, 4, 5] = out525 := by decide +kernel

def out526 : List Schedule := []

theorem checked526 : fastSearch 3 10 [2, 1, 7, 6, 3, 0, 4, 5] = out526 := by decide +kernel

def out527 : List Schedule := []

theorem checked527 : fastSearch 3 10 [1, 2, 0, 3, 7, 6, 5, 4] = out527 := by decide +kernel

def out528 : List Schedule := []

theorem checked528 : fastSearch 3 10 [2, 1, 3, 0, 7, 6, 5, 4] = out528 := by decide +kernel

def out529 : List Schedule := []

theorem checked529 : fastSearch 3 10 [2, 1, 0, 7, 6, 3, 5, 4] = out529 := by decide +kernel

def out530 : List Schedule := [[[[1, 2, 7], [6], [3], [0], [5], [4]], [[7], [2], [1, 6], [3], [0, 5], [4]], [[7], [2], [6], [1, 3, 5], [0], [4]], [[7], [2, 6], [5], [3], [1], [0, 4]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[1, 2, 7], [6], [3], [0], [5], [4]], [[7], [2], [1, 6], [3], [0, 5], [4]], [[7], [2, 6], [1], [3], [5], [0, 4]], [[7], [6], [2], [1, 3, 5], [4], [0]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[1, 2, 7], [6], [3], [0], [5], [4]], [[7], [2], [1, 6], [3], [0, 5], [4]], [[7], [2, 6], [1, 3, 5], [0, 4]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[1], [2, 7], [6], [3], [0, 5], [4]], [[1, 7], [2], [6], [3], [5], [0, 4]], [[7], [1, 2, 6], [3], [5], [4], [0]], [[7], [6], [2], [1, 3, 5], [4], [0]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

theorem checked530 : fastSearch 3 10 [1, 2, 7, 6, 3, 0, 5, 4] = out530 := by decide +kernel

def out531 : List Schedule := [[[[2], [1, 7], [6], [3], [0, 5], [4]], [[2, 7], [1, 6], [3], [5], [0], [4]], [[7], [2], [6], [1, 3, 5], [0], [4]], [[7], [2, 6], [5], [3], [1], [0, 4]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [1, 7], [6], [3], [0, 5], [4]], [[2, 7], [1, 6], [3], [5], [0], [4]], [[7], [2, 6], [1], [3], [5], [0, 4]], [[7], [6], [2], [1, 3, 5], [4], [0]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]], [[[2], [1, 7], [6], [3], [0, 5], [4]], [[2, 7], [1, 6], [3], [5], [0], [4]], [[7], [2, 6], [1, 3, 5], [0, 4]], [[7], [6], [2, 5], [3], [1, 4], [0]], [[7], [6], [5], [2, 3, 4], [1], [0]]]]

theorem checked531 : fastSearch 3 10 [2, 1, 7, 6, 3, 0, 5, 4] = out531 := by decide +kernel

theorem next532 : fastNext 3 [1, 2, 0, 3, 6, 7, 4, 5] = [[[1], [2], [0, 3, 6], [7], [4], [5]], [[1, 2], [0], [3], [6, 7], [4], [5]], [[1, 2], [0, 3, 6, 7], [4], [5]], [[1, 2], [0], [3], [6], [7], [4, 5]], [[1, 2], [0, 3, 6], [7], [4, 5]], [[1], [2], [0], [3], [6, 7], [4, 5]], [[1, 2], [0, 3], [6, 7], [4, 5]], [[1, 2], [0], [3, 6, 7], [4, 5]], [[1], [2], [0, 3, 6, 7], [4, 5]], [[1, 2], [0, 3, 6, 7], [4, 5]]] := by decide +kernel

def out533 : List Schedule := []

theorem checked533 : fastSearch 3 11 [1, 6, 3, 2, 0, 7, 4, 5] = out533 := by decide +kernel

theorem next534 : fastNext 3 [1, 0, 2, 3, 6, 4, 7, 5] = [[[1], [0], [2, 3, 6], [4], [7], [5]], [[1], [0, 2], [3], [6], [4, 7], [5]], [[1], [0, 2, 3, 6], [4, 7], [5]]] := by decide +kernel

def out535 : List Schedule := []

theorem checked535 : fastSearch 3 10 [1, 3, 6, 2, 7, 0, 4, 5] = out535 := by decide +kernel

def out536 : List Schedule := []

theorem checked536 : fastSearch 3 10 [1, 3, 6, 2, 0, 7, 5, 4] = out536 := by decide +kernel

def out537 : List Schedule := []

theorem checked537 : fastSearch 3 10 [1, 3, 2, 6, 7, 0, 5, 4] = out537 := by decide +kernel

def out538 : List Schedule := []

theorem checked538 : fastSearch 3 10 [3, 1, 6, 2, 7, 0, 5, 4] = out538 := by decide +kernel

theorem next539 : fastNext 3 [1, 3, 2, 6, 0, 7, 4, 5] = [[[1], [3], [2, 6], [0, 7], [4], [5]], [[1], [3], [2, 6], [0], [7], [4, 5]], [[1], [3], [2], [6], [0, 7], [4, 5]], [[1, 3], [2, 6], [0, 7], [4, 5]]] := by decide +kernel

end MarkedDeterminantCoverage3
