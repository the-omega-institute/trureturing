/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction28
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction28.next560
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next560 : fastNext 6 [3, 0, 2, 1, 4, 7, 5, 6] = [[[3], [0, 2], [1, 4], [7], [5], [6]], [[3], [0, 2], [1], [4, 7], [5], [6]], [[3], [0], [2], [1, 4, 7], [5], [6]], [[3], [0], [2], [1, 4, 7], [5, 6]]] := by decide +kernel

def out561 : List Schedule := []

theorem checked561 : fastSearch 6 11 [3, 0, 2, 4, 7, 1, 5, 6] = out561 := by decide +kernel

def out562 : List Schedule := []

theorem checked562 : fastSearch 6 10 [4, 3, 0, 2, 7, 1, 5, 6] = out562 := by decide +kernel

def out563 : List Schedule := []

theorem checked563 : fastSearch 6 10 [3, 0, 4, 7, 2, 1, 5, 6] = out563 := by decide +kernel

def out564 : List Schedule := []

theorem checked564 : fastSearch 6 10 [0, 4, 3, 7, 2, 1, 5, 6] = out564 := by decide +kernel

def out565 : List Schedule := []

theorem checked565 : fastSearch 6 10 [3, 0, 4, 2, 7, 5, 1, 6] = out565 := by decide +kernel

def out566 : List Schedule := []

theorem checked566 : fastSearch 6 10 [0, 4, 3, 2, 7, 5, 1, 6] = out566 := by decide +kernel

def out567 : List Schedule := []

theorem checked567 : fastSearch 6 10 [0, 3, 4, 7, 2, 5, 1, 6] = out567 := by decide +kernel

def out568 : List Schedule := []

theorem checked568 : fastSearch 6 10 [4, 3, 0, 7, 2, 5, 1, 6] = out568 := by decide +kernel

def out569 : List Schedule := []

theorem checked569 : fastSearch 6 10 [4, 3, 0, 2, 7, 1, 6, 5] = out569 := by decide +kernel

def out570 : List Schedule := []

theorem checked570 : fastSearch 6 10 [4, 3, 0, 2, 7, 6, 5, 1] = out570 := by decide +kernel

def out571 : List Schedule := []

theorem checked571 : fastSearch 6 10 [3, 0, 4, 7, 2, 6, 5, 1] = out571 := by decide +kernel

def out572 : List Schedule := []

theorem checked572 : fastSearch 6 10 [0, 4, 3, 7, 2, 6, 5, 1] = out572 := by decide +kernel

def out573 : List Schedule := []

theorem checked573 : fastSearch 6 10 [4, 3, 0, 7, 2, 6, 5, 1] = out573 := by decide +kernel

theorem next574 : fastNext 6 [0, 3, 4, 2, 7, 1, 5, 6] = [[[0, 3, 4], [2], [7], [1], [5], [6]], [[0, 3], [4], [2, 7], [1], [5], [6]], [[0], [3, 4], [2, 7], [1], [5], [6]], [[0, 3], [4], [2], [7], [1, 5], [6]], [[0], [3, 4], [2], [7], [1, 5], [6]], [[0], [3], [4], [2, 7], [1, 5], [6]], [[0, 3, 4], [2, 7], [1, 5], [6]], [[0, 3, 4], [2], [7], [1], [5, 6]], [[0, 3, 4], [2], [7], [1, 5, 6]], [[0, 3], [4], [2, 7], [1, 5, 6]], [[0], [3, 4], [2, 7], [1, 5, 6]], [[0, 3, 4], [2, 7], [1, 5, 6]]] := by decide +kernel

def out575 : List Schedule := []

theorem checked575 : fastSearch 6 11 [3, 0, 4, 2, 7, 1, 6, 5] = out575 := by decide +kernel

theorem next576 : fastNext 6 [0, 3, 2, 4, 1, 7, 5, 6] = [[[0, 3], [2, 4], [1], [7], [5], [6]], [[0, 3], [2], [4], [1, 7], [5], [6]], [[0], [3], [2, 4], [1, 7], [5], [6]], [[0, 3], [2, 4], [1, 7], [5, 6]]] := by decide +kernel

def out577 : List Schedule := []

theorem checked577 : fastSearch 6 12 [0, 3, 2, 1, 7, 5, 4, 6] = out577 := by decide +kernel

theorem next578 : fastNext 6 [0, 3, 2, 1, 4, 5, 7, 6] = [[[0, 3], [2], [1, 4], [5], [7], [6]], [[0, 3], [2], [1], [4, 5], [7], [6]], [[0], [3], [2], [1, 4, 5], [7], [6]], [[0, 3], [2], [1], [4], [5, 7], [6]], [[0], [3], [2], [1, 4], [5, 7], [6]], [[0], [3], [2], [1], [4, 5, 7], [6]]] := by decide +kernel

def out579 : List Schedule := []

theorem checked579 : fastSearch 6 13 [3, 2, 1, 0, 4, 5, 7, 6] = out579 := by decide +kernel

end MarkedDeterminantCoverage6
