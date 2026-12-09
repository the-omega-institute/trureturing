/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction26
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction26.checked520
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out520 : List Schedule := []

theorem checked520 : fastSearch 6 10 [2, 3, 1, 5, 7, 4, 0, 6] = out520 := by decide +kernel

def out521 : List Schedule := []

theorem checked521 : fastSearch 6 10 [3, 2, 5, 1, 7, 4, 0, 6] = out521 := by decide +kernel

theorem next522 : fastNext 6 [2, 3, 1, 5, 0, 4, 7, 6] = [[[2, 3], [1, 5], [0], [4], [7], [6]], [[2, 3], [1], [5], [0, 4], [7], [6]], [[2], [3], [1, 5], [0, 4], [7], [6]], [[2, 3], [1], [5], [0], [4, 7], [6]], [[2], [3], [1, 5], [0], [4, 7], [6]], [[2], [3], [1], [5], [0, 4, 7], [6]], [[2, 3], [1, 5], [0, 4, 7], [6]]] := by decide +kernel

def out523 : List Schedule := []

theorem checked523 : fastSearch 6 11 [2, 3, 1, 0, 5, 7, 4, 6] = out523 := by decide +kernel

def out524 : List Schedule := []

theorem checked524 : fastSearch 6 10 [2, 5, 3, 1, 0, 7, 4, 6] = out524 := by decide +kernel

def out525 : List Schedule := []

theorem checked525 : fastSearch 6 10 [2, 3, 1, 5, 7, 0, 4, 6] = out525 := by decide +kernel

def out526 : List Schedule := []

theorem checked526 : fastSearch 6 10 [2, 1, 5, 3, 7, 0, 4, 6] = out526 := by decide +kernel

def out527 : List Schedule := []

theorem checked527 : fastSearch 6 10 [2, 5, 3, 1, 0, 7, 6, 4] = out527 := by decide +kernel

theorem next528 : fastNext 6 [2, 1, 3, 5, 0, 7, 4, 6] = [[[2], [1, 3, 5], [0], [7], [4], [6]], [[2], [1, 3], [5], [0, 7], [4], [6]], [[2], [1], [3, 5], [0, 7], [4], [6]], [[2], [1, 3, 5], [0], [7], [4, 6]]] := by decide +kernel

theorem next529 : fastNext 6 [2, 1, 3, 0, 5, 4, 7, 6] = [[[2], [1, 3], [0, 5], [4], [7], [6]], [[2], [1, 3], [0], [5], [4, 7], [6]], [[2], [1], [3], [0, 5], [4, 7], [6]]] := by decide +kernel

def out530 : List Schedule := []

theorem checked530 : fastSearch 6 11 [2, 3, 1, 4, 0, 7, 5, 6] = out530 := by decide +kernel

def out531 : List Schedule := []

theorem checked531 : fastSearch 6 11 [2, 3, 1, 0, 7, 4, 5, 6] = out531 := by decide +kernel

def out532 : List Schedule := []

theorem checked532 : fastSearch 6 11 [2, 1, 3, 7, 4, 0, 5, 6] = out532 := by decide +kernel

def out533 : List Schedule := []

theorem checked533 : fastSearch 6 11 [2, 1, 3, 7, 4, 0, 6, 5] = out533 := by decide +kernel

theorem next534 : fastNext 6 [2, 1, 3, 0, 4, 7, 5, 6] = [[[2], [1, 3], [0, 4], [7], [5], [6]], [[2], [1, 3], [0], [4, 7], [5], [6]], [[2], [1], [3], [0, 4, 7], [5], [6]], [[2], [1], [3], [0, 4, 7], [5, 6]]] := by decide +kernel

def out535 : List Schedule := []

theorem checked535 : fastSearch 6 10 [2, 4, 1, 7, 0, 3, 5, 6] = out535 := by decide +kernel

def out536 : List Schedule := []

theorem checked536 : fastSearch 6 10 [2, 1, 4, 7, 0, 5, 3, 6] = out536 := by decide +kernel

def out537 : List Schedule := []

theorem checked537 : fastSearch 6 10 [2, 4, 1, 7, 0, 6, 5, 3] = out537 := by decide +kernel

theorem next538 : fastNext 6 [2, 1, 4, 0, 7, 3, 5, 6] = [[[2], [1, 4], [0, 7], [3], [5], [6]], [[2], [1, 4], [0], [7], [3, 5], [6]], [[2], [1], [4], [0, 7], [3, 5], [6]], [[2], [1, 4], [0, 7], [3, 5, 6]]] := by decide +kernel

theorem next539 : fastNext 6 [2, 1, 0, 4, 3, 7, 5, 6] = [[[2], [1], [0, 4], [3, 7], [5], [6]]] := by decide +kernel

end MarkedDeterminantCoverage6
