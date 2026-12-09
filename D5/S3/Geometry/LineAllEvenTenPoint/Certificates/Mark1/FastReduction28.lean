/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction28
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction28.checked560
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out560 : List Schedule := []

theorem checked560 : fastSearch 1 12 [2, 1, 0, 4, 7, 5, 3, 6] = out560 := by decide +kernel

def out561 : List Schedule := []

theorem checked561 : fastSearch 1 12 [0, 4, 2, 1, 7, 5, 3, 6] = out561 := by decide +kernel

def out562 : List Schedule := []

theorem checked562 : fastSearch 1 12 [4, 2, 1, 0, 7, 5, 3, 6] = out562 := by decide +kernel

theorem next563 : fastNext 1 [0, 1, 2, 4, 3, 5, 7, 6] = [[[0, 1, 2], [4], [3], [5], [7], [6]], [[0], [1], [2, 4], [3, 5], [7], [6]], [[0, 1, 2, 4], [3, 5], [7], [6]], [[0], [1], [2, 4], [3], [5, 7], [6]], [[0, 1, 2, 4], [3], [5, 7], [6]], [[0], [1], [2], [4], [3, 5, 7], [6]], [[0, 1], [2], [4], [3, 5, 7], [6]], [[0], [1, 2], [4], [3, 5, 7], [6]], [[0, 1, 2], [4], [3, 5, 7], [6]], [[0], [1, 2, 4], [3, 5, 7], [6]], [[0, 1, 2, 4], [3, 5, 7], [6]]] := by decide +kernel

def out564 : List Schedule := []

theorem checked564 : fastSearch 1 13 [2, 1, 0, 4, 3, 5, 7, 6] = out564 := by decide +kernel

def out565 : List Schedule := []

theorem checked565 : fastSearch 1 13 [0, 4, 3, 2, 1, 5, 7, 6] = out565 := by decide +kernel

def out566 : List Schedule := []

theorem checked566 : fastSearch 1 13 [4, 3, 2, 1, 0, 5, 7, 6] = out566 := by decide +kernel

def out567 : List Schedule := []

theorem checked567 : fastSearch 1 11 [5, 1, 0, 3, 2, 4, 7, 6] = out567 := by decide +kernel

def out568 : List Schedule := []

theorem checked568 : fastSearch 1 11 [0, 1, 5, 3, 7, 4, 2, 6] = out568 := by decide +kernel

def out569 : List Schedule := []

theorem checked569 : fastSearch 1 11 [1, 0, 5, 3, 7, 4, 2, 6] = out569 := by decide +kernel

def out570 : List Schedule := []

theorem checked570 : fastSearch 1 11 [0, 5, 1, 3, 7, 4, 2, 6] = out570 := by decide +kernel

def out571 : List Schedule := []

theorem checked571 : fastSearch 1 11 [5, 1, 0, 3, 7, 4, 2, 6] = out571 := by decide +kernel

theorem next572 : fastNext 1 [0, 1, 5, 3, 2, 4, 7, 6] = [[[0, 1, 5], [3], [2], [4], [7], [6]], [[0], [1], [5], [3], [2, 4, 7], [6]], [[0, 1], [5], [3], [2, 4, 7], [6]], [[0], [1, 5], [3], [2, 4, 7], [6]], [[0, 1, 5], [3], [2, 4, 7], [6]]] := by decide +kernel

def out573 : List Schedule := []

theorem checked573 : fastSearch 1 11 [1, 5, 0, 3, 4, 2, 7, 6] = out573 := by decide +kernel

def out574 : List Schedule := []

theorem checked574 : fastSearch 1 11 [1, 5, 0, 3, 2, 7, 4, 6] = out574 := by decide +kernel

theorem next575 : fastNext 1 [1, 0, 5, 3, 2, 4, 7, 6] = [[[1], [0, 5], [3], [2, 4], [7], [6]], [[1], [0, 5], [3], [2], [4, 7], [6]], [[1], [0], [5], [3], [2, 4, 7], [6]]] := by decide +kernel

def out576 : List Schedule := []

theorem checked576 : fastSearch 1 12 [5, 3, 2, 1, 0, 4, 7, 6] = out576 := by decide +kernel

def out577 : List Schedule := []

theorem checked577 : fastSearch 1 11 [3, 1, 0, 2, 5, 7, 4, 6] = out577 := by decide +kernel

def out578 : List Schedule := []

theorem checked578 : fastSearch 1 11 [0, 1, 3, 7, 5, 2, 4, 6] = out578 := by decide +kernel

def out579 : List Schedule := []

theorem checked579 : fastSearch 1 10 [1, 7, 3, 0, 5, 2, 4, 6] = out579 := by decide +kernel

end MarkedDeterminantCoverage1
