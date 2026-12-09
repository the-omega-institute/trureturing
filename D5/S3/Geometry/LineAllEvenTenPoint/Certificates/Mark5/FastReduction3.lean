/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction3
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction3.checked60
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out60 : List Schedule := []

theorem checked60 : fastSearch 5 11 [1, 3, 0, 2, 6, 5, 7, 4] = out60 := by decide +kernel

def out61 : List Schedule := []

theorem checked61 : fastSearch 5 11 [1, 0, 3, 6, 2, 5, 7, 4] = out61 := by decide +kernel

theorem next62 : fastNext 5 [1, 0, 3, 2, 6, 5, 4, 7] = [[[1], [0, 3], [2, 6], [5], [4], [7]], [[1], [0, 3], [2], [6], [5], [4, 7]], [[1], [0], [3], [2, 6], [5], [4, 7]]] := by decide +kernel

def out63 : List Schedule := [[[[1], [3], [0, 6], [5], [4], [2, 7]], [[1, 3, 6], [0, 5], [4], [7], [2]], [[6], [3], [1, 5], [0, 4, 7], [2]], [[6], [3], [5], [1, 7], [4], [0, 2]], [[6], [3, 5, 7], [1], [4], [2], [0]], [[6, 7], [5], [3], [1, 4], [2], [0]], [[7], [6], [5], [3, 4], [1, 2], [0]]]]

theorem checked63 : fastSearch 5 12 [1, 3, 0, 6, 5, 4, 2, 7] = out63 := by decide +kernel

def out64 : List Schedule := []

theorem checked64 : fastSearch 5 11 [3, 1, 2, 0, 4, 5, 7, 6] = out64 := by decide +kernel

def out65 : List Schedule := []

theorem checked65 : fastSearch 5 11 [1, 3, 4, 2, 0, 5, 7, 6] = out65 := by decide +kernel

def out66 : List Schedule := []

theorem checked66 : fastSearch 5 11 [3, 1, 5, 4, 2, 0, 7, 6] = out66 := by decide +kernel

def out67 : List Schedule := []

theorem checked67 : fastSearch 5 11 [1, 3, 4, 2, 0, 7, 5, 6] = out67 := by decide +kernel

def out68 : List Schedule := []

theorem checked68 : fastSearch 5 11 [1, 3, 0, 2, 7, 5, 4, 6] = out68 := by decide +kernel

def out69 : List Schedule := []

theorem checked69 : fastSearch 5 11 [3, 1, 2, 0, 7, 5, 4, 6] = out69 := by decide +kernel

def out70 : List Schedule := []

theorem checked70 : fastSearch 5 11 [3, 1, 0, 7, 5, 4, 2, 6] = out70 := by decide +kernel

def out71 : List Schedule := []

theorem checked71 : fastSearch 5 11 [1, 3, 7, 5, 4, 2, 0, 6] = out71 := by decide +kernel

def out72 : List Schedule := []

theorem checked72 : fastSearch 5 11 [3, 1, 7, 5, 4, 2, 0, 6] = out72 := by decide +kernel

theorem next73 : fastNext 5 [1, 3, 0, 2, 4, 5, 7, 6] = [[[1, 3], [0, 2], [4], [5], [7], [6]], [[1, 3], [0], [2, 4], [5], [7], [6]], [[1], [3], [0, 2, 4], [5], [7], [6]], [[1, 3], [0, 2, 4, 5], [7], [6]], [[1], [3], [0, 2, 4], [5, 7], [6]], [[1], [3], [0], [2], [4, 5, 7], [6]], [[1, 3], [0, 2], [4, 5, 7], [6]], [[1, 3], [0], [2, 4, 5, 7], [6]], [[1], [3], [0, 2, 4, 5, 7], [6]], [[1, 3], [0, 2, 4, 5, 7], [6]]] := by decide +kernel

def out74 : List Schedule := []

theorem checked74 : fastSearch 5 11 [1, 4, 3, 0, 2, 5, 7, 6] = out74 := by decide +kernel

def out75 : List Schedule := []

theorem checked75 : fastSearch 5 11 [1, 4, 3, 0, 5, 2, 7, 6] = out75 := by decide +kernel

def out76 : List Schedule := []

theorem checked76 : fastSearch 5 11 [1, 4, 3, 0, 2, 7, 5, 6] = out76 := by decide +kernel

def out77 : List Schedule := []

theorem checked77 : fastSearch 5 10 [1, 4, 3, 0, 7, 5, 2, 6] = out77 := by decide +kernel

def out78 : List Schedule := []

theorem checked78 : fastSearch 5 10 [1, 3, 0, 7, 4, 5, 2, 6] = out78 := by decide +kernel

def out79 : List Schedule := []

theorem checked79 : fastSearch 5 10 [1, 0, 7, 4, 3, 5, 2, 6] = out79 := by decide +kernel

end MarkedDeterminantCoverage5
