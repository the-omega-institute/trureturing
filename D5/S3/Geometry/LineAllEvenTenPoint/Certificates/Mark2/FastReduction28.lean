/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction28
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction28.next560
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next560 : fastNext 2 [0, 1, 2, 5, 3, 7, 4, 6] = [[[0], [1, 2, 5], [3], [7], [4], [6]], [[0, 1], [2], [5], [3, 7], [4], [6]], [[0, 1, 2, 5], [3, 7], [4], [6]], [[0, 1], [2], [5], [3], [7], [4, 6]], [[0, 1, 2, 5], [3], [7], [4, 6]], [[0], [1], [2], [5], [3, 7], [4, 6]], [[0, 1, 2], [5], [3, 7], [4, 6]], [[0, 1], [2, 5], [3, 7], [4, 6]], [[0], [1, 2, 5], [3, 7], [4, 6]], [[0, 1, 2, 5], [3, 7], [4, 6]]] := by decide +kernel

def out561 : List Schedule := []

theorem checked561 : fastSearch 2 10 [2, 5, 1, 7, 0, 3, 4, 6] = out561 := by decide +kernel

def out562 : List Schedule := []

theorem checked562 : fastSearch 2 10 [2, 5, 1, 0, 7, 4, 3, 6] = out562 := by decide +kernel

def out563 : List Schedule := []

theorem checked563 : fastSearch 2 10 [2, 1, 5, 7, 0, 4, 3, 6] = out563 := by decide +kernel

def out564 : List Schedule := []

theorem checked564 : fastSearch 2 10 [2, 5, 1, 0, 7, 3, 6, 4] = out564 := by decide +kernel

def out565 : List Schedule := []

theorem checked565 : fastSearch 2 10 [2, 1, 5, 7, 0, 3, 6, 4] = out565 := by decide +kernel

def out566 : List Schedule := []

theorem checked566 : fastSearch 2 10 [2, 1, 5, 0, 7, 6, 4, 3] = out566 := by decide +kernel

def out567 : List Schedule := []

theorem checked567 : fastSearch 2 10 [2, 5, 1, 7, 0, 6, 4, 3] = out567 := by decide +kernel

theorem next568 : fastNext 2 [2, 1, 5, 0, 7, 3, 4, 6] = [[[2], [1, 5], [0, 7], [3], [4], [6]], [[2], [1, 5], [0], [7], [3, 4], [6]], [[2], [1], [5], [0, 7], [3, 4], [6]], [[2], [1, 5], [0], [7], [3], [4, 6]], [[2], [1], [5], [0, 7], [3], [4, 6]], [[2], [1], [5], [0], [7], [3, 4, 6]], [[2], [1, 5], [0, 7], [3, 4, 6]]] := by decide +kernel

def out569 : List Schedule := []

theorem checked569 : fastSearch 2 11 [2, 1, 5, 0, 3, 7, 6, 4] = out569 := by decide +kernel

theorem next570 : fastNext 2 [2, 1, 0, 5, 3, 7, 4, 6] = [[[2], [1], [0, 5], [3, 7], [4], [6]], [[2], [1], [0, 5], [3], [7], [4, 6]], [[2], [1], [0], [5], [3, 7], [4, 6]]] := by decide +kernel

def out571 : List Schedule := []

theorem checked571 : fastSearch 2 12 [1, 0, 5, 3, 2, 7, 4, 6] = out571 := by decide +kernel

def out572 : List Schedule := [[[[0, 5], [3], [2], [1, 7], [4], [6]], [[5], [0], [3], [2, 7], [1, 4, 6]], [[5], [0, 3, 7], [2, 6], [4], [1]], [[5, 7], [3], [0, 6], [2], [4], [1]], [[7], [5], [3], [6], [0, 2, 4], [1]], [[7], [5], [3, 6], [4], [2], [0, 1]], [[7], [5, 6], [3, 4], [2], [1], [0]]]]

theorem checked572 : fastSearch 2 12 [0, 5, 3, 2, 1, 7, 4, 6] = out572 := by decide +kernel

def out573 : List Schedule := []

theorem checked573 : fastSearch 2 12 [5, 3, 2, 1, 0, 7, 4, 6] = out573 := by decide +kernel

theorem next574 : fastNext 2 [0, 1, 2, 3, 5, 4, 7, 6] = [[[0], [1, 2, 3], [5], [4], [7], [6]], [[0, 1], [2], [3, 5], [4], [7], [6]], [[0, 1, 2, 3, 5], [4], [7], [6]], [[0, 1], [2], [3], [5], [4, 7], [6]], [[0, 1, 2, 3], [5], [4, 7], [6]], [[0], [1], [2], [3, 5], [4, 7], [6]], [[0, 1, 2], [3, 5], [4, 7], [6]], [[0, 1], [2, 3, 5], [4, 7], [6]], [[0], [1, 2, 3, 5], [4, 7], [6]], [[0, 1, 2, 3, 5], [4, 7], [6]]] := by decide +kernel

def out575 : List Schedule := []

theorem checked575 : fastSearch 2 11 [2, 5, 1, 3, 4, 0, 7, 6] = out575 := by decide +kernel

def out576 : List Schedule := []

theorem checked576 : fastSearch 2 11 [2, 5, 1, 3, 0, 7, 4, 6] = out576 := by decide +kernel

def out577 : List Schedule := []

theorem checked577 : fastSearch 2 11 [2, 1, 5, 3, 7, 4, 0, 6] = out577 := by decide +kernel

theorem next578 : fastNext 2 [2, 1, 5, 3, 0, 4, 7, 6] = [[[2], [1, 5], [3], [0, 4], [7], [6]], [[2], [1, 5], [3], [0], [4, 7], [6]], [[2], [1], [5], [3], [0, 4, 7], [6]]] := by decide +kernel

def out579 : List Schedule := []

theorem checked579 : fastSearch 2 10 [2, 3, 5, 1, 7, 0, 4, 6] = out579 := by decide +kernel

end MarkedDeterminantCoverage2
