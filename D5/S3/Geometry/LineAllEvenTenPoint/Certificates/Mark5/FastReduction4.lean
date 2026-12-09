/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction4
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction4.checked80
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out80 : List Schedule := []

theorem checked80 : fastSearch 5 10 [1, 3, 0, 4, 7, 5, 6, 2] = out80 := by decide +kernel

def out81 : List Schedule := []

theorem checked81 : fastSearch 5 10 [1, 0, 4, 3, 7, 5, 6, 2] = out81 := by decide +kernel

def out82 : List Schedule := []

theorem checked82 : fastSearch 5 10 [1, 0, 3, 7, 4, 5, 6, 2] = out82 := by decide +kernel

theorem next83 : fastNext 5 [1, 0, 3, 4, 7, 5, 2, 6] = [[[1], [0, 3, 4], [7], [5], [2], [6]], [[1], [0, 3], [4, 7], [5], [2], [6]], [[1], [0], [3, 4, 7], [5], [2], [6]], [[1], [0, 3], [4], [7], [5], [2, 6]], [[1], [0], [3, 4], [7], [5], [2, 6]], [[1], [0], [3], [4, 7], [5], [2, 6]]] := by decide +kernel

def out84 : List Schedule := []

theorem checked84 : fastSearch 5 11 [1, 4, 3, 0, 7, 5, 2, 6] = out84 := by decide +kernel

theorem next85 : fastNext 5 [1, 0, 3, 4, 2, 5, 7, 6] = [[[1], [0, 3, 4], [2], [5], [7], [6]], [[1], [0, 3, 4], [2, 5], [7], [6]], [[1], [0, 3, 4], [2], [5, 7], [6]], [[1], [0], [3], [4], [2, 5, 7], [6]], [[1], [0, 3, 4], [2, 5, 7], [6]]] := by decide +kernel

def out86 : List Schedule := []

theorem checked86 : fastSearch 5 12 [1, 3, 0, 5, 4, 2, 7, 6] = out86 := by decide +kernel

def out87 : List Schedule := []

theorem checked87 : fastSearch 5 11 [3, 1, 0, 4, 7, 2, 6, 5] = out87 := by decide +kernel

def out88 : List Schedule := []

theorem checked88 : fastSearch 5 10 [4, 3, 1, 0, 7, 2, 6, 5] = out88 := by decide +kernel

def out89 : List Schedule := []

theorem checked89 : fastSearch 5 10 [3, 1, 4, 7, 0, 2, 6, 5] = out89 := by decide +kernel

def out90 : List Schedule := []

theorem checked90 : fastSearch 5 10 [1, 4, 3, 7, 0, 2, 6, 5] = out90 := by decide +kernel

def out91 : List Schedule := []

theorem checked91 : fastSearch 5 10 [3, 1, 4, 0, 7, 6, 2, 5] = out91 := by decide +kernel

def out92 : List Schedule := []

theorem checked92 : fastSearch 5 10 [1, 4, 3, 0, 7, 6, 2, 5] = out92 := by decide +kernel

def out93 : List Schedule := []

theorem checked93 : fastSearch 5 10 [1, 3, 4, 7, 0, 6, 2, 5] = out93 := by decide +kernel

def out94 : List Schedule := []

theorem checked94 : fastSearch 5 10 [4, 3, 1, 7, 0, 6, 2, 5] = out94 := by decide +kernel

theorem next95 : fastNext 5 [1, 3, 4, 0, 7, 2, 6, 5] = [[[1, 3, 4], [0], [7], [2], [6], [5]], [[1, 3], [4], [0, 7], [2], [6], [5]], [[1], [3, 4], [0, 7], [2], [6], [5]], [[1, 3], [4], [0], [7], [2, 6], [5]], [[1], [3, 4], [0], [7], [2, 6], [5]], [[1], [3], [4], [0, 7], [2, 6], [5]], [[1, 3, 4], [0, 7], [2, 6], [5]]] := by decide +kernel

theorem next96 : fastNext 5 [1, 3, 0, 4, 2, 7, 6, 5] = [[[1, 3], [0, 4], [2], [7], [6], [5]], [[1, 3], [0], [4], [2, 7], [6], [5]], [[1], [3], [0, 4], [2, 7], [6], [5]]] := by decide +kernel

def out97 : List Schedule := []

theorem checked97 : fastSearch 5 12 [1, 3, 0, 2, 7, 6, 5, 4] = out97 := by decide +kernel

def out98 : List Schedule := []

theorem checked98 : fastSearch 5 12 [1, 0, 3, 7, 6, 5, 4, 2] = out98 := by decide +kernel

def out99 : List Schedule := []

theorem checked99 : fastSearch 5 12 [1, 3, 0, 7, 6, 5, 4, 2] = out99 := by decide +kernel

end MarkedDeterminantCoverage5
