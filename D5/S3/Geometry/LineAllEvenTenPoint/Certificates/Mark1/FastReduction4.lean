/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction4
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction4.checked80
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out80 : List Schedule := []

theorem checked80 : fastSearch 1 10 [0, 1, 5, 6, 3, 2, 7, 4] = out80 := by decide +kernel

def out81 : List Schedule := []

theorem checked81 : fastSearch 1 10 [5, 1, 0, 6, 3, 2, 7, 4] = out81 := by decide +kernel

def out82 : List Schedule := []

theorem checked82 : fastSearch 1 10 [0, 1, 5, 3, 6, 7, 4, 2] = out82 := by decide +kernel

def out83 : List Schedule := []

theorem checked83 : fastSearch 1 10 [1, 0, 5, 3, 6, 7, 4, 2] = out83 := by decide +kernel

def out84 : List Schedule := []

theorem checked84 : fastSearch 1 10 [0, 5, 1, 3, 6, 7, 4, 2] = out84 := by decide +kernel

def out85 : List Schedule := []

theorem checked85 : fastSearch 1 10 [5, 1, 0, 3, 6, 7, 4, 2] = out85 := by decide +kernel

def out86 : List Schedule := []

theorem checked86 : fastSearch 1 10 [5, 1, 0, 6, 3, 7, 4, 2] = out86 := by decide +kernel

theorem next87 : fastNext 1 [0, 1, 5, 3, 6, 2, 4, 7] = [[[0, 1, 5], [3], [6], [2], [4], [7]], [[0], [1], [5], [3, 6], [2, 4], [7]], [[0, 1, 5], [3, 6], [2, 4], [7]], [[0], [1], [5], [3, 6], [2], [4, 7]], [[0, 1, 5], [3, 6], [2], [4, 7]], [[0], [1], [5], [3], [6], [2, 4, 7]], [[0, 1], [5], [3], [6], [2, 4, 7]], [[0], [1, 5], [3], [6], [2, 4, 7]], [[0, 1, 5], [3], [6], [2, 4, 7]], [[0, 1, 5], [3, 6], [2, 4, 7]]] := by decide +kernel

def out88 : List Schedule := []

theorem checked88 : fastSearch 1 11 [5, 3, 1, 0, 6, 2, 4, 7] = out88 := by decide +kernel

def out89 : List Schedule := []

theorem checked89 : fastSearch 1 11 [0, 1, 5, 3, 2, 6, 7, 4] = out89 := by decide +kernel

def out90 : List Schedule := []

theorem checked90 : fastSearch 1 11 [5, 3, 1, 0, 2, 6, 7, 4] = out90 := by decide +kernel

def out91 : List Schedule := []

theorem checked91 : fastSearch 1 10 [3, 1, 0, 5, 6, 2, 7, 4] = out91 := by decide +kernel

def out92 : List Schedule := []

theorem checked92 : fastSearch 1 10 [0, 1, 6, 5, 3, 2, 7, 4] = out92 := by decide +kernel

def out93 : List Schedule := []

theorem checked93 : fastSearch 1 10 [1, 0, 6, 5, 3, 2, 7, 4] = out93 := by decide +kernel

def out94 : List Schedule := []

theorem checked94 : fastSearch 1 10 [6, 5, 3, 1, 0, 2, 7, 4] = out94 := by decide +kernel

def out95 : List Schedule := []

theorem checked95 : fastSearch 1 10 [0, 1, 5, 3, 6, 7, 2, 4] = out95 := by decide +kernel

def out96 : List Schedule := []

theorem checked96 : fastSearch 1 10 [5, 3, 1, 0, 6, 7, 2, 4] = out96 := by decide +kernel

def out97 : List Schedule := []

theorem checked97 : fastSearch 1 10 [0, 1, 3, 6, 5, 7, 2, 4] = out97 := by decide +kernel

def out98 : List Schedule := []

theorem checked98 : fastSearch 1 10 [3, 1, 0, 6, 5, 7, 2, 4] = out98 := by decide +kernel

def out99 : List Schedule := []

theorem checked99 : fastSearch 1 10 [0, 6, 5, 3, 1, 7, 2, 4] = out99 := by decide +kernel

end MarkedDeterminantCoverage1
