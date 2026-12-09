/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction4
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction4.checked80
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out80 : List Schedule := []

theorem checked80 : fastSearch 2 12 [1, 2, 0, 4, 3, 7, 6, 5] = out80 := by decide +kernel

def out81 : List Schedule := []

theorem checked81 : fastSearch 2 12 [1, 0, 4, 2, 3, 7, 6, 5] = out81 := by decide +kernel

def out82 : List Schedule := []

theorem checked82 : fastSearch 2 12 [1, 4, 2, 0, 3, 7, 6, 5] = out82 := by decide +kernel

def out83 : List Schedule := []

theorem checked83 : fastSearch 2 12 [1, 2, 0, 4, 7, 6, 5, 3] = out83 := by decide +kernel

def out84 : List Schedule := []

theorem checked84 : fastSearch 2 12 [1, 0, 4, 2, 7, 6, 5, 3] = out84 := by decide +kernel

def out85 : List Schedule := []

theorem checked85 : fastSearch 2 12 [1, 4, 2, 0, 7, 6, 5, 3] = out85 := by decide +kernel

theorem next86 : fastNext 2 [1, 0, 2, 4, 3, 5, 6, 7] = [[[1], [0, 2, 4], [3], [5], [6], [7]], [[1], [0], [2], [4], [3, 5, 6], [7]], [[1], [0, 2], [4], [3, 5, 6], [7]], [[1], [0], [2, 4], [3, 5, 6], [7]], [[1], [0, 2, 4], [3, 5, 6], [7]], [[1], [0], [2], [4], [3, 5], [6, 7]], [[1], [0, 2, 4], [3, 5], [6, 7]], [[1], [0], [2], [4], [3], [5, 6, 7]], [[1], [0, 2], [4], [3], [5, 6, 7]], [[1], [0], [2, 4], [3], [5, 6, 7]], [[1], [0, 2, 4], [3], [5, 6, 7]], [[1], [0, 2], [4], [3, 5, 6, 7]], [[1], [0], [2, 4], [3, 5, 6, 7]], [[1], [0, 2, 4], [3, 5, 6, 7]]] := by decide +kernel

def out87 : List Schedule := []

theorem checked87 : fastSearch 2 13 [4, 3, 2, 1, 0, 5, 6, 7] = out87 := by decide +kernel

def out88 : List Schedule := []

theorem checked88 : fastSearch 2 11 [3, 1, 2, 5, 0, 4, 6, 7] = out88 := by decide +kernel

def out89 : List Schedule := []

theorem checked89 : fastSearch 2 11 [3, 1, 2, 0, 5, 6, 4, 7] = out89 := by decide +kernel

def out90 : List Schedule := []

theorem checked90 : fastSearch 2 11 [1, 3, 2, 5, 0, 6, 4, 7] = out90 := by decide +kernel

def out91 : List Schedule := []

theorem checked91 : fastSearch 2 11 [3, 1, 2, 0, 5, 4, 7, 6] = out91 := by decide +kernel

def out92 : List Schedule := [[[[1], [3], [2, 5], [0, 4, 7], [6]], [[1, 3, 5], [2, 7], [4], [0], [6]], [[5], [3], [1, 7], [2], [4], [0, 6]], [[5], [3, 7], [1, 2, 4, 6], [0]], [[5, 7], [3, 6], [4], [2], [1], [0]], [[7], [5, 6], [3, 4], [2], [1], [0]]]]

theorem checked92 : fastSearch 2 11 [1, 3, 2, 5, 0, 4, 7, 6] = out92 := by decide +kernel

def out93 : List Schedule := []

theorem checked93 : fastSearch 2 11 [1, 3, 2, 0, 5, 7, 6, 4] = out93 := by decide +kernel

def out94 : List Schedule := []

theorem checked94 : fastSearch 2 11 [3, 1, 2, 5, 0, 7, 6, 4] = out94 := by decide +kernel

theorem next95 : fastNext 2 [1, 3, 2, 0, 5, 4, 6, 7] = [[[1, 3], [2], [0, 5], [4], [6], [7]], [[1, 3], [2], [0], [5], [4, 6], [7]], [[1], [3], [2], [0, 5], [4, 6], [7]], [[1, 3], [2], [0], [5], [4], [6, 7]], [[1], [3], [2], [0, 5], [4], [6, 7]], [[1], [3], [2], [0], [5], [4, 6, 7]], [[1, 3], [2], [0, 5], [4, 6, 7]]] := by decide +kernel

def out96 : List Schedule := []

theorem checked96 : fastSearch 2 10 [5, 1, 2, 3, 0, 6, 4, 7] = out96 := by decide +kernel

def out97 : List Schedule := []

theorem checked97 : fastSearch 2 10 [5, 1, 2, 0, 6, 3, 4, 7] = out97 := by decide +kernel

def out98 : List Schedule := []

theorem checked98 : fastSearch 2 10 [1, 5, 2, 6, 3, 0, 4, 7] = out98 := by decide +kernel

def out99 : List Schedule := []

theorem checked99 : fastSearch 2 10 [5, 1, 2, 0, 3, 6, 7, 4] = out99 := by decide +kernel

end MarkedDeterminantCoverage2
