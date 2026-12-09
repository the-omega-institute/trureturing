/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction4
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction4.checked80
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out80 : List Schedule := []

theorem checked80 : fastSearch 0 9 [0, 4, 2, 5, 6, 7, 1, 3] = out80 := by decide +kernel

def out81 : List Schedule := []

theorem checked81 : fastSearch 0 9 [0, 2, 5, 4, 6, 7, 1, 3] = out81 := by decide +kernel

def out82 : List Schedule := []

theorem checked82 : fastSearch 0 9 [5, 4, 2, 0, 6, 7, 1, 3] = out82 := by decide +kernel

def out83 : List Schedule := []

theorem checked83 : fastSearch 0 9 [0, 2, 4, 6, 5, 7, 1, 3] = out83 := by decide +kernel

def out84 : List Schedule := []

theorem checked84 : fastSearch 0 9 [4, 2, 0, 6, 5, 7, 1, 3] = out84 := by decide +kernel

def out85 : List Schedule := []

theorem checked85 : fastSearch 0 9 [6, 5, 4, 2, 0, 7, 1, 3] = out85 := by decide +kernel

theorem next86 : fastNext 0 [0, 2, 4, 5, 6, 1, 7, 3] = [[[0], [2, 4, 5], [6], [1], [7], [3]], [[0], [2, 4], [5, 6], [1], [7], [3]], [[0], [2], [4, 5, 6], [1], [7], [3]], [[0, 2], [4, 5, 6], [1], [7], [3]], [[0, 2, 4, 5, 6], [1], [7], [3]], [[0], [2, 4], [5], [6], [1, 7], [3]], [[0], [2], [4, 5], [6], [1, 7], [3]], [[0, 2, 4, 5], [6], [1, 7], [3]], [[0], [2], [4], [5, 6], [1, 7], [3]], [[0, 2, 4], [5, 6], [1, 7], [3]], [[0, 2, 4, 5, 6], [1, 7], [3]]] := by decide +kernel

def out87 : List Schedule := []

theorem checked87 : fastSearch 0 10 [4, 2, 0, 5, 6, 1, 7, 3] = out87 := by decide +kernel

def out88 : List Schedule := []

theorem checked88 : fastSearch 0 10 [2, 0, 5, 4, 6, 1, 7, 3] = out88 := by decide +kernel

def out89 : List Schedule := []

theorem checked89 : fastSearch 0 10 [0, 5, 4, 2, 6, 1, 7, 3] = out89 := by decide +kernel

def out90 : List Schedule := []

theorem checked90 : fastSearch 0 10 [5, 4, 2, 0, 6, 1, 7, 3] = out90 := by decide +kernel

theorem next91 : fastNext 0 [0, 2, 4, 5, 1, 6, 3, 7] = [[[0], [2, 4, 5], [1], [6], [3], [7]], [[0], [2, 4], [5], [1, 6], [3], [7]], [[0], [2], [4, 5], [1, 6], [3], [7]], [[0, 2, 4, 5], [1, 6], [3], [7]], [[0], [2, 4], [5], [1], [6], [3, 7]], [[0], [2], [4, 5], [1], [6], [3, 7]], [[0, 2, 4, 5], [1], [6], [3, 7]], [[0], [2], [4], [5], [1, 6], [3, 7]], [[0, 2, 4], [5], [1, 6], [3, 7]], [[0, 2], [4, 5], [1, 6], [3, 7]], [[0], [2, 4, 5], [1, 6], [3, 7]], [[0, 2, 4, 5], [1, 6], [3, 7]]] := by decide +kernel

def out92 : List Schedule := []

theorem checked92 : fastSearch 0 11 [4, 2, 0, 5, 1, 6, 3, 7] = out92 := by decide +kernel

def out93 : List Schedule := []

theorem checked93 : fastSearch 0 11 [0, 4, 2, 1, 5, 3, 7, 6] = out93 := by decide +kernel

def out94 : List Schedule := []

theorem checked94 : fastSearch 0 10 [0, 5, 4, 2, 1, 3, 7, 6] = out94 := by decide +kernel

def out95 : List Schedule := []

theorem checked95 : fastSearch 0 10 [0, 2, 5, 4, 3, 1, 7, 6] = out95 := by decide +kernel

def out96 : List Schedule := []

theorem checked96 : fastSearch 0 10 [5, 4, 2, 0, 3, 1, 7, 6] = out96 := by decide +kernel

def out97 : List Schedule := []

theorem checked97 : fastSearch 0 10 [0, 4, 2, 5, 1, 7, 3, 6] = out97 := by decide +kernel

def out98 : List Schedule := []

theorem checked98 : fastSearch 0 10 [0, 2, 5, 4, 1, 7, 3, 6] = out98 := by decide +kernel

def out99 : List Schedule := []

theorem checked99 : fastSearch 0 10 [5, 4, 2, 0, 1, 7, 3, 6] = out99 := by decide +kernel

end MarkedDeterminantCoverage0
