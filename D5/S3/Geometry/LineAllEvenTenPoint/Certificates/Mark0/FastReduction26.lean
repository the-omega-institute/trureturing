/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction26
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction26.next520
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next520 : fastNext 0 [0, 3, 1, 5, 2, 4, 6, 7] = [[[0], [3], [1, 5], [2, 4], [6], [7]], [[0], [3], [1, 5], [2], [4, 6], [7]], [[0], [3], [1], [5], [2, 4, 6], [7]], [[0, 3], [1], [5], [2, 4, 6], [7]], [[0], [3], [1, 5], [2], [4], [6, 7]], [[0], [3], [1], [5], [2, 4], [6, 7]], [[0, 3], [1, 5], [2, 4], [6, 7]], [[0], [3], [1], [5], [2], [4, 6, 7]], [[0, 3], [1], [5], [2], [4, 6, 7]], [[0, 3], [1], [5], [2, 4, 6, 7]], [[0, 3], [1, 5], [2, 4, 6, 7]]] := by decide +kernel

def out521 : List Schedule := []

theorem checked521 : fastSearch 0 11 [0, 3, 5, 2, 1, 6, 4, 7] = out521 := by decide +kernel

def out522 : List Schedule := []

theorem checked522 : fastSearch 0 11 [3, 0, 5, 2, 1, 6, 4, 7] = out522 := by decide +kernel

def out523 : List Schedule := []

theorem checked523 : fastSearch 0 11 [0, 3, 1, 6, 5, 2, 4, 7] = out523 := by decide +kernel

def out524 : List Schedule := []

theorem checked524 : fastSearch 0 11 [3, 0, 1, 6, 5, 2, 4, 7] = out524 := by decide +kernel

def out525 : List Schedule := []

theorem checked525 : fastSearch 0 11 [3, 0, 6, 5, 2, 1, 4, 7] = out525 := by decide +kernel

def out526 : List Schedule := []

theorem checked526 : fastSearch 0 10 [0, 3, 5, 1, 2, 7, 6, 4] = out526 := by decide +kernel

def out527 : List Schedule := []

theorem checked527 : fastSearch 0 10 [0, 3, 1, 5, 7, 6, 2, 4] = out527 := by decide +kernel

def out528 : List Schedule := []

theorem checked528 : fastSearch 0 10 [3, 0, 1, 5, 7, 6, 2, 4] = out528 := by decide +kernel

theorem next529 : fastNext 0 [0, 3, 1, 5, 2, 6, 7, 4] = [[[0], [3], [1, 5], [2, 6], [7], [4]], [[0], [3], [1, 5], [2], [6, 7], [4]], [[0], [3], [1], [5], [2, 6, 7], [4]], [[0, 3], [1], [5], [2, 6, 7], [4]]] := by decide +kernel

def out530 : List Schedule := []

theorem checked530 : fastSearch 0 11 [0, 3, 1, 2, 6, 5, 7, 4] = out530 := by decide +kernel

def out531 : List Schedule := []

theorem checked531 : fastSearch 0 11 [3, 0, 2, 1, 6, 5, 7, 4] = out531 := by decide +kernel

def out532 : List Schedule := []

theorem checked532 : fastSearch 0 11 [3, 0, 6, 5, 2, 1, 7, 4] = out532 := by decide +kernel

theorem next533 : fastNext 0 [0, 3, 1, 2, 5, 6, 4, 7] = [[[0], [3], [1, 2, 5], [6], [4], [7]], [[0, 3], [1, 2, 5], [6], [4], [7]], [[0], [3], [1, 2], [5, 6], [4], [7]], [[0], [3], [1], [2, 5, 6], [4], [7]], [[0, 3], [1], [2, 5, 6], [4], [7]], [[0, 3], [1, 2, 5, 6], [4], [7]], [[0], [3], [1, 2], [5], [6], [4, 7]], [[0], [3], [1], [2, 5], [6], [4, 7]], [[0], [3], [1], [2], [5, 6], [4, 7]], [[0, 3], [1, 2], [5, 6], [4, 7]], [[0, 3], [1, 2, 5, 6], [4, 7]]] := by decide +kernel

def out534 : List Schedule := []

theorem checked534 : fastSearch 0 11 [0, 5, 3, 1, 2, 6, 4, 7] = out534 := by decide +kernel

def out535 : List Schedule := []

theorem checked535 : fastSearch 0 10 [0, 3, 6, 5, 1, 2, 4, 7] = out535 := by decide +kernel

def out536 : List Schedule := []

theorem checked536 : fastSearch 0 10 [3, 0, 6, 5, 1, 2, 4, 7] = out536 := by decide +kernel

def out537 : List Schedule := []

theorem checked537 : fastSearch 0 10 [0, 3, 5, 1, 6, 4, 2, 7] = out537 := by decide +kernel

def out538 : List Schedule := []

theorem checked538 : fastSearch 0 10 [0, 3, 1, 6, 5, 4, 2, 7] = out538 := by decide +kernel

def out539 : List Schedule := []

theorem checked539 : fastSearch 0 10 [0, 3, 1, 6, 5, 2, 7, 4] = out539 := by decide +kernel

end MarkedDeterminantCoverage0
