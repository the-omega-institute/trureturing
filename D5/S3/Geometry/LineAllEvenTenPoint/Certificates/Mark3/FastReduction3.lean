/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction3
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction3.checked60
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out60 : List Schedule := [[[[4], [5], [0], [3], [1, 6, 7], [2]], [[4], [5], [0, 3, 7], [6], [1], [2]], [[4], [5], [7], [3], [0, 6], [1, 2]], [[4, 5, 7], [3, 6], [0], [2], [1]], [[7], [5], [4, 6], [3], [0, 2], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]]]

theorem checked60 : fastSearch 3 9 [4, 5, 0, 3, 1, 6, 7, 2] = out60 := by decide +kernel

def out61 : List Schedule := [[[[4], [0, 5], [3], [6], [1, 7], [2]], [[4], [5], [0, 3, 6, 7], [1, 2]], [[4, 5, 7], [6], [3], [0], [2], [1]], [[7], [5], [4, 6], [3], [0, 2], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]], [[[4], [0, 5], [3], [6], [1, 7], [2]], [[4], [5], [0, 3, 6, 7], [1, 2]], [[4], [5, 7], [6], [3], [0, 2], [1]], [[4, 7], [5], [6], [3], [2], [0, 1]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[4], [0, 5], [3], [6], [1, 7], [2]], [[4, 5], [0, 3, 6, 7], [1, 2]], [[5], [4, 7], [6], [3], [0, 2], [1]], [[5, 7], [4, 6], [3], [2], [0], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]]]

theorem checked61 : fastSearch 3 9 [4, 0, 5, 3, 6, 1, 7, 2] = out61 := by decide +kernel

theorem next62 : fastNext 3 [4, 0, 5, 3, 1, 6, 2, 7] = [[[4], [0, 5], [3], [1, 6], [2], [7]], [[4], [0, 5], [3], [1], [6], [2, 7]], [[4], [0], [5], [3], [1, 6], [2, 7]]] := by decide +kernel

def out63 : List Schedule := [[[[0, 5], [4], [3], [1, 6], [2], [7]], [[5], [0], [4], [3, 6], [1, 2, 7]], [[5], [0, 4, 6], [3], [7], [2], [1]], [[5], [6], [4], [0, 3, 7], [2], [1]], [[5, 6], [4, 7], [3], [0], [2], [1]], [[6], [5, 7], [4], [3], [0, 2], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]]]

theorem checked63 : fastSearch 3 10 [0, 5, 4, 3, 1, 6, 2, 7] = out63 := by decide +kernel

def out64 : List Schedule := [[[[0, 4, 5], [3, 6], [2], [1], [7]], [[5], [4], [0, 6], [3], [2], [1, 7]], [[5], [4, 6], [0], [3], [2, 7], [1]], [[5], [6], [4], [0, 3, 7], [2], [1]], [[5, 6], [4, 7], [3], [0], [2], [1]], [[6], [5, 7], [4], [3], [0, 2], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]], [[[0, 4], [5], [3], [6], [2], [1, 7]], [[4], [0, 5], [3], [6], [2, 7], [1]], [[4, 5], [0, 3, 6, 7], [2], [1]], [[5], [4, 7], [6], [3], [0, 2], [1]], [[5, 7], [4, 6], [3], [2], [0], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]]]

theorem checked64 : fastSearch 3 10 [0, 4, 5, 3, 6, 2, 1, 7] = out64 := by decide +kernel

def out65 : List Schedule := []

theorem checked65 : fastSearch 3 10 [5, 4, 0, 3, 6, 2, 1, 7] = out65 := by decide +kernel

def out66 : List Schedule := [[[[4], [0, 5], [3], [1], [2, 7], [6]], [[4], [5], [0], [3], [1, 7], [2, 6]], [[4], [5], [0, 3, 7], [1], [6], [2]], [[4], [5, 7], [3], [0], [1, 6], [2]], [[4, 7], [5], [3], [0, 6], [1], [2]], [[7], [4], [5], [3, 6], [0, 1, 2]], [[7], [4, 5, 6], [3], [2], [1], [0]]], [[[4], [0, 5], [3], [1], [2, 7], [6]], [[4], [5], [0], [3], [1, 7], [2, 6]], [[4], [5], [0, 3, 7], [1], [6], [2]], [[4], [5], [7], [3], [0, 1, 6], [2]], [[4, 5, 7], [3, 6], [1], [0], [2]], [[7], [5], [4, 6], [3], [1], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked66 : fastSearch 3 10 [4, 0, 5, 3, 1, 2, 7, 6] = out66 := by decide +kernel

def out67 : List Schedule := []

theorem checked67 : fastSearch 3 10 [0, 5, 4, 3, 1, 2, 7, 6] = out67 := by decide +kernel

def out68 : List Schedule := []

theorem checked68 : fastSearch 3 10 [0, 4, 5, 3, 2, 1, 7, 6] = out68 := by decide +kernel

def out69 : List Schedule := []

theorem checked69 : fastSearch 3 10 [5, 4, 0, 3, 2, 1, 7, 6] = out69 := by decide +kernel

def out70 : List Schedule := [[[[0, 4], [5], [3], [1, 7], [6], [2]], [[4], [0, 5], [3], [7], [1, 6], [2]], [[4], [5], [0, 3, 7], [6], [1], [2]], [[4], [5], [7], [3], [0, 6], [1, 2]], [[4, 5, 7], [3, 6], [0], [2], [1]], [[7], [5], [4, 6], [3], [0, 2], [1]], [[7], [5, 6], [4], [3], [2], [0, 1]]]]

theorem checked70 : fastSearch 3 10 [0, 4, 5, 3, 1, 7, 6, 2] = out70 := by decide +kernel

def out71 : List Schedule := []

theorem checked71 : fastSearch 3 10 [5, 4, 0, 3, 1, 7, 6, 2] = out71 := by decide +kernel

def out72 : List Schedule := []

theorem checked72 : fastSearch 3 10 [5, 4, 0, 3, 7, 6, 2, 1] = out72 := by decide +kernel

theorem next73 : fastNext 3 [0, 4, 5, 3, 1, 2, 6, 7] = [[[0, 4, 5], [3], [1], [2], [6], [7]], [[0, 4], [5], [3], [1, 2], [6], [7]], [[0], [4, 5], [3], [1, 2], [6], [7]], [[0, 4], [5], [3], [1], [2, 6], [7]], [[0], [4, 5], [3], [1], [2, 6], [7]], [[0], [4], [5], [3], [1, 2, 6], [7]], [[0, 4, 5], [3], [1, 2, 6], [7]], [[0, 4], [5], [3], [1], [2], [6, 7]], [[0], [4, 5], [3], [1], [2], [6, 7]], [[0], [4], [5], [3], [1, 2], [6, 7]], [[0, 4, 5], [3], [1, 2], [6, 7]], [[0], [4], [5], [3], [1], [2, 6, 7]], [[0, 4, 5], [3], [1], [2, 6, 7]], [[0, 4, 5], [3], [1, 2, 6, 7]]] := by decide +kernel

def out74 : List Schedule := []

theorem checked74 : fastSearch 3 10 [4, 6, 5, 3, 1, 0, 2, 7] = out74 := by decide +kernel

def out75 : List Schedule := []

theorem checked75 : fastSearch 3 10 [4, 5, 3, 1, 0, 6, 7, 2] = out75 := by decide +kernel

def out76 : List Schedule := []

theorem checked76 : fastSearch 3 10 [4, 0, 1, 3, 6, 5, 7, 2] = out76 := by decide +kernel

def out77 : List Schedule := []

theorem checked77 : fastSearch 3 10 [4, 3, 1, 0, 6, 5, 7, 2] = out77 := by decide +kernel

def out78 : List Schedule := [[[[4], [0, 6], [5], [3], [1, 7], [2]], [[4], [6], [0, 5], [3], [7], [1, 2]], [[4], [6], [5], [0, 3, 7], [2], [1]], [[4, 6], [5], [7], [3], [0, 2], [1]], [[6], [4, 5, 7], [3], [2], [0], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]], [[[4], [0, 6], [5], [3], [1, 7], [2]], [[4], [6], [0, 5], [3], [7], [1, 2]], [[4], [6], [5], [0, 3, 7], [2], [1]], [[4], [6], [5, 7], [3], [0, 2], [1]], [[4, 6, 7], [5], [3], [2], [0], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

theorem checked78 : fastSearch 3 10 [4, 0, 6, 5, 3, 1, 7, 2] = out78 := by decide +kernel

def out79 : List Schedule := []

theorem checked79 : fastSearch 3 10 [4, 6, 5, 3, 1, 0, 7, 2] = out79 := by decide +kernel

end MarkedDeterminantCoverage3
