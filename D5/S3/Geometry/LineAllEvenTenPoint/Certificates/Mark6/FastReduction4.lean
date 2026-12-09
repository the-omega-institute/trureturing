/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction4
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction4.checked80
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out80 : List Schedule := []

theorem checked80 : fastSearch 6 12 [1, 3, 0, 4, 2, 7, 6, 5] = out80 := by decide +kernel

def out81 : List Schedule := []

theorem checked81 : fastSearch 6 12 [1, 3, 0, 2, 7, 6, 5, 4] = out81 := by decide +kernel

def out82 : List Schedule := []

theorem checked82 : fastSearch 6 12 [1, 0, 3, 7, 6, 5, 4, 2] = out82 := by decide +kernel

def out83 : List Schedule := []

theorem checked83 : fastSearch 6 12 [1, 3, 0, 7, 6, 5, 4, 2] = out83 := by decide +kernel

theorem next84 : fastNext 6 [1, 0, 3, 2, 4, 5, 6, 7] = [[[1], [0, 3], [2, 4], [5], [6], [7]], [[1], [0, 3], [2], [4, 5], [6], [7]], [[1], [0], [3], [2, 4, 5], [6], [7]], [[1], [0, 3], [2, 4, 5, 6], [7]], [[1], [0], [3], [2, 4, 5], [6, 7]], [[1], [0], [3], [2], [4], [5, 6, 7]], [[1], [0, 3], [2, 4], [5, 6, 7]], [[1], [0, 3], [2], [4, 5, 6, 7]], [[1], [0], [3], [2, 4, 5, 6, 7]], [[1], [0, 3], [2, 4, 5, 6, 7]]] := by decide +kernel

def out85 : List Schedule := []

theorem checked85 : fastSearch 6 11 [3, 4, 2, 0, 1, 5, 6, 7] = out85 := by decide +kernel

def out86 : List Schedule := []

theorem checked86 : fastSearch 6 11 [3, 2, 0, 4, 5, 1, 6, 7] = out86 := by decide +kernel

def out87 : List Schedule := []

theorem checked87 : fastSearch 6 11 [3, 0, 4, 2, 5, 1, 6, 7] = out87 := by decide +kernel

def out88 : List Schedule := []

theorem checked88 : fastSearch 6 11 [3, 4, 2, 0, 1, 6, 5, 7] = out88 := by decide +kernel

def out89 : List Schedule := []

theorem checked89 : fastSearch 6 11 [3, 4, 2, 0, 6, 5, 1, 7] = out89 := by decide +kernel

def out90 : List Schedule := []

theorem checked90 : fastSearch 6 11 [3, 4, 2, 0, 1, 5, 7, 6] = out90 := by decide +kernel

def out91 : List Schedule := []

theorem checked91 : fastSearch 6 11 [3, 0, 2, 4, 1, 7, 6, 5] = out91 := by decide +kernel

def out92 : List Schedule := []

theorem checked92 : fastSearch 6 11 [3, 4, 2, 0, 1, 7, 6, 5] = out92 := by decide +kernel

def out93 : List Schedule := []

theorem checked93 : fastSearch 6 11 [3, 2, 0, 4, 7, 6, 5, 1] = out93 := by decide +kernel

def out94 : List Schedule := []

theorem checked94 : fastSearch 6 11 [3, 0, 4, 2, 7, 6, 5, 1] = out94 := by decide +kernel

def out95 : List Schedule := []

theorem checked95 : fastSearch 6 11 [3, 4, 2, 0, 7, 6, 5, 1] = out95 := by decide +kernel

theorem next96 : fastNext 6 [3, 0, 2, 4, 1, 5, 6, 7] = [[[3], [0, 2, 4], [1], [5], [6], [7]], [[3], [0, 2], [4], [1, 5], [6], [7]], [[3], [0], [2, 4], [1, 5], [6], [7]], [[3], [0, 2, 4], [1], [5, 6], [7]], [[3], [0, 2, 4], [1, 5, 6], [7]], [[3], [0, 2, 4], [1], [5], [6, 7]], [[3], [0], [2], [4], [1], [5, 6, 7]], [[3], [0, 2, 4], [1], [5, 6, 7]], [[3], [0, 2], [4], [1, 5, 6, 7]], [[3], [0], [2, 4], [1, 5, 6, 7]], [[3], [0, 2, 4], [1, 5, 6, 7]]] := by decide +kernel

def out97 : List Schedule := []

theorem checked97 : fastSearch 6 12 [3, 0, 2, 1, 5, 4, 6, 7] = out97 := by decide +kernel

def out98 : List Schedule := []

theorem checked98 : fastSearch 6 12 [0, 3, 2, 5, 4, 1, 6, 7] = out98 := by decide +kernel

def out99 : List Schedule := []

theorem checked99 : fastSearch 6 12 [3, 0, 2, 6, 5, 4, 1, 7] = out99 := by decide +kernel

end MarkedDeterminantCoverage6
