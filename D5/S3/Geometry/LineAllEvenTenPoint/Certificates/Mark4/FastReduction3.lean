/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction3
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction3.checked60
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out60 : List Schedule := []

theorem checked60 : fastSearch 4 8 [5, 3, 1, 7, 4, 0, 2, 6] = out60 := by decide +kernel

def out61 : List Schedule := []

theorem checked61 : fastSearch 4 8 [3, 1, 7, 5, 4, 0, 2, 6] = out61 := by decide +kernel

def out62 : List Schedule := [[[[1, 7], [5], [3], [4], [0], [2, 6]], [[7], [1, 5], [3], [4], [0, 6], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked62 : fastSearch 4 8 [1, 7, 5, 3, 4, 0, 2, 6] = out62 := by decide +kernel

def out63 : List Schedule := []

theorem checked63 : fastSearch 4 8 [3, 1, 5, 7, 4, 2, 0, 6] = out63 := by decide +kernel

def out64 : List Schedule := []

theorem checked64 : fastSearch 4 8 [1, 5, 3, 7, 4, 2, 0, 6] = out64 := by decide +kernel

def out65 : List Schedule := []

theorem checked65 : fastSearch 4 8 [1, 3, 7, 5, 4, 2, 0, 6] = out65 := by decide +kernel

def out66 : List Schedule := []

theorem checked66 : fastSearch 4 8 [3, 1, 5, 7, 4, 0, 6, 2] = out66 := by decide +kernel

def out67 : List Schedule := [[[[1, 5], [3, 7], [4], [0], [6], [2]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [5], [3, 7], [4], [0, 6], [2]], [[1, 5, 7], [3], [4], [6], [0], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked67 : fastSearch 4 8 [1, 5, 3, 7, 4, 0, 6, 2] = out67 := by decide +kernel

def out68 : List Schedule := []

theorem checked68 : fastSearch 4 8 [1, 3, 7, 5, 4, 0, 6, 2] = out68 := by decide +kernel

def out69 : List Schedule := []

theorem checked69 : fastSearch 4 8 [1, 3, 5, 7, 4, 6, 2, 0] = out69 := by decide +kernel

def out70 : List Schedule := []

theorem checked70 : fastSearch 4 8 [5, 3, 1, 7, 4, 6, 2, 0] = out70 := by decide +kernel

def out71 : List Schedule := []

theorem checked71 : fastSearch 4 8 [3, 1, 7, 5, 4, 6, 2, 0] = out71 := by decide +kernel

def out72 : List Schedule := []

theorem checked72 : fastSearch 4 8 [1, 7, 5, 3, 4, 6, 2, 0] = out72 := by decide +kernel

def out73 : List Schedule := []

theorem checked73 : fastSearch 4 8 [7, 5, 3, 1, 4, 6, 2, 0] = out73 := by decide +kernel

theorem next74 : fastNext 4 [1, 3, 5, 7, 4, 0, 2, 6] = [[[1, 3, 5], [7], [4], [0], [2], [6]], [[1, 3], [5, 7], [4], [0], [2], [6]], [[1], [3, 5, 7], [4], [0], [2], [6]], [[1, 3], [5], [7], [4], [0, 2], [6]], [[1], [3, 5], [7], [4], [0, 2], [6]], [[1], [3], [5, 7], [4], [0, 2], [6]], [[1, 3], [5], [7], [4], [0], [2, 6]], [[1], [3, 5], [7], [4], [0], [2, 6]], [[1], [3], [5, 7], [4], [0], [2, 6]], [[1], [3], [5], [7], [4], [0, 2, 6]], [[1, 3, 5], [7], [4], [0, 2, 6]], [[1, 3], [5, 7], [4], [0, 2, 6]], [[1], [3, 5, 7], [4], [0, 2, 6]], [[1, 3, 5, 7], [4], [0, 2, 6]]] := by decide +kernel

def out75 : List Schedule := []

theorem checked75 : fastSearch 4 9 [5, 3, 1, 7, 4, 0, 2, 6] = out75 := by decide +kernel

def out76 : List Schedule := []

theorem checked76 : fastSearch 4 9 [3, 1, 5, 7, 4, 0, 6, 2] = out76 := by decide +kernel

def out77 : List Schedule := [[[[1, 5], [3, 7], [4], [0], [6], [2]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [5], [3, 7], [4], [0, 6], [2]], [[1, 5, 7], [3], [4], [6], [0], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked77 : fastSearch 4 9 [1, 5, 3, 7, 4, 0, 6, 2] = out77 := by decide +kernel

def out78 : List Schedule := []

theorem checked78 : fastSearch 4 9 [5, 3, 1, 7, 4, 0, 6, 2] = out78 := by decide +kernel

theorem next79 : fastNext 4 [1, 3, 5, 0, 4, 7, 2, 6] = [[[1, 3, 5], [0], [4], [7], [2], [6]], [[1, 3, 5], [0, 4], [7], [2], [6]], [[1, 3, 5], [0], [4, 7], [2], [6]], [[1], [3], [5], [0, 4, 7], [2], [6]], [[1, 3, 5], [0, 4, 7], [2], [6]], [[1, 3], [5], [0], [4], [7], [2, 6]], [[1], [3, 5], [0], [4], [7], [2, 6]], [[1, 3], [5], [0, 4, 7], [2, 6]], [[1], [3, 5], [0, 4, 7], [2, 6]], [[1, 3, 5], [0, 4, 7], [2, 6]]] := by decide +kernel

end MarkedDeterminantCoverage4
