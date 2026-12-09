/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction4
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction4.checked80
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out80 : List Schedule := []

theorem checked80 : fastSearch 7 10 [1, 4, 3, 5, 0, 2, 6, 7] = out80 := by decide +kernel

def out81 : List Schedule := []

theorem checked81 : fastSearch 7 10 [1, 4, 3, 0, 5, 6, 2, 7] = out81 := by decide +kernel

def out82 : List Schedule := []

theorem checked82 : fastSearch 7 9 [4, 3, 1, 5, 0, 6, 2, 7] = out82 := by decide +kernel

def out83 : List Schedule := []

theorem checked83 : fastSearch 7 9 [1, 5, 4, 3, 0, 6, 2, 7] = out83 := by decide +kernel

def out84 : List Schedule := []

theorem checked84 : fastSearch 7 9 [3, 1, 4, 5, 6, 0, 2, 7] = out84 := by decide +kernel

def out85 : List Schedule := []

theorem checked85 : fastSearch 7 9 [1, 4, 3, 5, 6, 0, 2, 7] = out85 := by decide +kernel

def out86 : List Schedule := []

theorem checked86 : fastSearch 7 9 [1, 3, 5, 4, 6, 0, 2, 7] = out86 := by decide +kernel

def out87 : List Schedule := []

theorem checked87 : fastSearch 7 9 [4, 3, 1, 5, 0, 6, 7, 2] = out87 := by decide +kernel

def out88 : List Schedule := []

theorem checked88 : fastSearch 7 9 [1, 5, 4, 3, 0, 6, 7, 2] = out88 := by decide +kernel

def out89 : List Schedule := []

theorem checked89 : fastSearch 7 9 [5, 4, 3, 1, 0, 6, 7, 2] = out89 := by decide +kernel

def out90 : List Schedule := []

theorem checked90 : fastSearch 7 9 [3, 1, 5, 4, 6, 0, 7, 2] = out90 := by decide +kernel

def out91 : List Schedule := []

theorem checked91 : fastSearch 7 9 [5, 4, 3, 1, 6, 0, 7, 2] = out91 := by decide +kernel

theorem next92 : fastNext 7 [1, 3, 4, 5, 0, 6, 2, 7] = [[[1, 3, 4], [5], [0], [6], [2], [7]], [[1, 3], [4, 5], [0], [6], [2], [7]], [[1], [3, 4, 5], [0], [6], [2], [7]], [[1, 3], [4], [5], [0, 6], [2], [7]], [[1], [3, 4], [5], [0, 6], [2], [7]], [[1], [3], [4, 5], [0, 6], [2], [7]], [[1, 3, 4], [5], [0], [6], [2, 7]], [[1], [3, 4, 5], [0], [6], [2, 7]], [[1, 3, 4, 5], [0], [6], [2, 7]], [[1, 3], [4, 5], [0, 6], [2, 7]], [[1, 3, 4, 5], [0, 6], [2, 7]]] := by decide +kernel

def out93 : List Schedule := []

theorem checked93 : fastSearch 7 10 [4, 3, 1, 5, 0, 6, 2, 7] = out93 := by decide +kernel

def out94 : List Schedule := []

theorem checked94 : fastSearch 7 10 [4, 3, 1, 0, 5, 2, 7, 6] = out94 := by decide +kernel

def out95 : List Schedule := []

theorem checked95 : fastSearch 7 10 [4, 3, 1, 0, 5, 7, 6, 2] = out95 := by decide +kernel

def out96 : List Schedule := []

theorem checked96 : fastSearch 7 10 [3, 1, 4, 5, 0, 7, 6, 2] = out96 := by decide +kernel

def out97 : List Schedule := []

theorem checked97 : fastSearch 7 10 [1, 4, 3, 5, 0, 7, 6, 2] = out97 := by decide +kernel

def out98 : List Schedule := []

theorem checked98 : fastSearch 7 10 [4, 3, 1, 5, 0, 7, 6, 2] = out98 := by decide +kernel

theorem next99 : fastNext 7 [1, 3, 4, 0, 5, 2, 6, 7] = [[[1, 3, 4], [0], [5], [2], [6], [7]], [[1, 3], [4], [0, 5], [2], [6], [7]], [[1], [3, 4], [0, 5], [2], [6], [7]], [[1, 3], [4], [0], [5], [2, 6], [7]], [[1], [3, 4], [0], [5], [2, 6], [7]], [[1], [3], [4], [0, 5], [2, 6], [7]], [[1, 3, 4], [0, 5], [2, 6], [7]], [[1, 3, 4], [0], [5], [2], [6, 7]], [[1, 3, 4], [0], [5], [2, 6, 7]], [[1, 3], [4], [0, 5], [2, 6, 7]], [[1], [3, 4], [0, 5], [2, 6, 7]], [[1, 3, 4], [0, 5], [2, 6, 7]]] := by decide +kernel

end MarkedDeterminantCoverage7
