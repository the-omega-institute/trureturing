/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction28
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction28.checked560
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out560 : List Schedule := []

theorem checked560 : fastSearch 5 12 [2, 1, 0, 7, 4, 3, 6, 5] = out560 := by decide +kernel

theorem next561 : fastNext 5 [2, 1, 0, 3, 4, 7, 6, 5] = [[[2], [1], [0, 3, 4], [7], [6], [5]], [[2], [1], [0, 3], [4, 7], [6], [5]], [[2], [1], [0], [3, 4, 7], [6], [5]]] := by decide +kernel

def out562 : List Schedule := []

theorem checked562 : fastSearch 5 11 [3, 1, 2, 0, 7, 4, 6, 5] = out562 := by decide +kernel

def out563 : List Schedule := []

theorem checked563 : fastSearch 5 11 [3, 1, 0, 7, 2, 4, 6, 5] = out563 := by decide +kernel

def out564 : List Schedule := []

theorem checked564 : fastSearch 5 11 [1, 3, 7, 2, 0, 4, 6, 5] = out564 := by decide +kernel

def out565 : List Schedule := []

theorem checked565 : fastSearch 5 11 [3, 1, 0, 2, 7, 6, 4, 5] = out565 := by decide +kernel

def out566 : List Schedule := []

theorem checked566 : fastSearch 5 11 [1, 3, 2, 0, 7, 6, 4, 5] = out566 := by decide +kernel

def out567 : List Schedule := []

theorem checked567 : fastSearch 5 10 [3, 1, 7, 0, 2, 6, 4, 5] = out567 := by decide +kernel

def out568 : List Schedule := []

theorem checked568 : fastSearch 5 10 [3, 1, 0, 7, 6, 2, 4, 5] = out568 := by decide +kernel

def out569 : List Schedule := []

theorem checked569 : fastSearch 5 10 [1, 3, 7, 0, 6, 2, 4, 5] = out569 := by decide +kernel

def out570 : List Schedule := []

theorem checked570 : fastSearch 5 10 [3, 1, 7, 0, 6, 2, 5, 4] = out570 := by decide +kernel

theorem next571 : fastNext 5 [1, 3, 0, 7, 2, 6, 4, 5] = [[[1, 3], [0, 7], [2], [6], [4], [5]], [[1, 3], [0], [7], [2, 6], [4], [5]], [[1], [3], [0, 7], [2, 6], [4], [5]], [[1, 3], [0, 7], [2, 6], [4, 5]]] := by decide +kernel

def out572 : List Schedule := []

theorem checked572 : fastSearch 5 11 [3, 1, 7, 2, 0, 6, 4, 5] = out572 := by decide +kernel

theorem next573 : fastNext 5 [1, 3, 0, 2, 7, 4, 6, 5] = [[[1, 3], [0, 2], [7], [4], [6], [5]], [[1, 3], [0], [2, 7], [4], [6], [5]], [[1], [3], [0, 2, 7], [4], [6], [5]], [[1, 3], [0], [2], [7], [4, 6], [5]], [[1], [3], [0, 2], [7], [4, 6], [5]], [[1], [3], [0], [2, 7], [4, 6], [5]], [[1, 3], [0, 2, 7], [4, 6], [5]]] := by decide +kernel

def out574 : List Schedule := []

theorem checked574 : fastSearch 5 11 [1, 7, 3, 0, 4, 2, 6, 5] = out574 := by decide +kernel

def out575 : List Schedule := []

theorem checked575 : fastSearch 5 11 [1, 3, 0, 7, 4, 6, 2, 5] = out575 := by decide +kernel

def out576 : List Schedule := []

theorem checked576 : fastSearch 5 11 [1, 0, 7, 3, 4, 6, 2, 5] = out576 := by decide +kernel

theorem next577 : fastNext 5 [1, 0, 3, 7, 4, 2, 6, 5] = [[[1], [0, 3, 7], [4], [2], [6], [5]], [[1], [0, 3], [7], [4], [2, 6], [5]], [[1], [0], [3, 7], [4], [2, 6], [5]]] := by decide +kernel

theorem next578 : fastNext 5 [1, 0, 3, 2, 4, 7, 6, 5] = [[[1], [0, 3], [2, 4], [7], [6], [5]], [[1], [0, 3], [2], [4, 7], [6], [5]], [[1], [0], [3], [2, 4, 7], [6], [5]]] := by decide +kernel

def out579 : List Schedule := []

theorem checked579 : fastSearch 5 12 [3, 0, 2, 1, 7, 4, 6, 5] = out579 := by decide +kernel

end MarkedDeterminantCoverage5
