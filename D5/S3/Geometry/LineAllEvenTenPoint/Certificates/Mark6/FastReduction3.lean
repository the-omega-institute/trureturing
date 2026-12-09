/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction3
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction3.checked60
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out60 : List Schedule := []

theorem checked60 : fastSearch 6 10 [1, 3, 5, 2, 7, 4, 0, 6] = out60 := by decide +kernel

def out61 : List Schedule := []

theorem checked61 : fastSearch 6 10 [5, 3, 1, 2, 7, 4, 0, 6] = out61 := by decide +kernel

theorem next62 : fastNext 6 [1, 3, 5, 2, 0, 4, 7, 6] = [[[1, 3, 5], [2], [0], [4], [7], [6]], [[1, 3], [5], [2], [0, 4], [7], [6]], [[1], [3, 5], [2], [0, 4], [7], [6]], [[1, 3], [5], [2], [0], [4, 7], [6]], [[1], [3, 5], [2], [0], [4, 7], [6]], [[1], [3], [5], [2], [0, 4, 7], [6]], [[1, 3, 5], [2], [0, 4, 7], [6]]] := by decide +kernel

def out63 : List Schedule := []

theorem checked63 : fastSearch 6 11 [1, 3, 0, 2, 5, 7, 6, 4] = out63 := by decide +kernel

def out64 : List Schedule := []

theorem checked64 : fastSearch 6 11 [3, 1, 2, 0, 5, 7, 6, 4] = out64 := by decide +kernel

def out65 : List Schedule := []

theorem checked65 : fastSearch 6 11 [3, 1, 0, 5, 2, 7, 6, 4] = out65 := by decide +kernel

def out66 : List Schedule := []

theorem checked66 : fastSearch 6 11 [1, 3, 5, 2, 0, 7, 6, 4] = out66 := by decide +kernel

def out67 : List Schedule := []

theorem checked67 : fastSearch 6 11 [3, 1, 5, 2, 0, 7, 6, 4] = out67 := by decide +kernel

theorem next68 : fastNext 6 [1, 3, 0, 2, 5, 4, 6, 7] = [[[1, 3], [0, 2], [5], [4], [6], [7]], [[1, 3], [0], [2, 5], [4], [6], [7]], [[1], [3], [0, 2, 5], [4], [6], [7]], [[1], [3], [0, 2, 5], [4, 6], [7]], [[1], [3], [0, 2, 5], [4], [6, 7]], [[1], [3], [0], [2], [5], [4, 6, 7]], [[1, 3], [0, 2], [5], [4, 6, 7]], [[1, 3], [0], [2, 5], [4, 6, 7]], [[1], [3], [0, 2, 5], [4, 6, 7]], [[1, 3], [0, 2, 5], [4, 6, 7]]] := by decide +kernel

def out69 : List Schedule := []

theorem checked69 : fastSearch 6 11 [1, 5, 3, 0, 4, 2, 6, 7] = out69 := by decide +kernel

def out70 : List Schedule := []

theorem checked70 : fastSearch 6 11 [1, 5, 3, 0, 4, 6, 2, 7] = out70 := by decide +kernel

def out71 : List Schedule := []

theorem checked71 : fastSearch 6 11 [1, 5, 3, 0, 4, 2, 7, 6] = out71 := by decide +kernel

def out72 : List Schedule := []

theorem checked72 : fastSearch 6 11 [1, 0, 3, 5, 4, 7, 6, 2] = out72 := by decide +kernel

def out73 : List Schedule := []

theorem checked73 : fastSearch 6 11 [1, 5, 3, 0, 4, 7, 6, 2] = out73 := by decide +kernel

theorem next74 : fastNext 6 [1, 0, 3, 5, 4, 2, 6, 7] = [[[1], [0, 3, 5], [4], [2], [6], [7]], [[1], [0, 3, 5], [4], [2, 6], [7]], [[1], [0, 3, 5], [4], [2], [6, 7]], [[1], [0], [3], [5], [4], [2, 6, 7]], [[1], [0, 3, 5], [4], [2, 6, 7]]] := by decide +kernel

def out75 : List Schedule := []

theorem checked75 : fastSearch 6 12 [1, 3, 0, 6, 5, 4, 2, 7] = out75 := by decide +kernel

def out76 : List Schedule := []

theorem checked76 : fastSearch 6 11 [1, 3, 0, 5, 4, 7, 2, 6] = out76 := by decide +kernel

def out77 : List Schedule := []

theorem checked77 : fastSearch 6 11 [1, 0, 5, 3, 4, 7, 2, 6] = out77 := by decide +kernel

theorem next78 : fastNext 6 [1, 0, 3, 5, 4, 2, 7, 6] = [[[1], [0, 3, 5], [4], [2], [7], [6]], [[1], [0, 3], [5], [4], [2, 7], [6]], [[1], [0], [3, 5], [4], [2, 7], [6]]] := by decide +kernel

def out79 : List Schedule := []

theorem checked79 : fastSearch 6 12 [1, 0, 3, 2, 4, 7, 6, 5] = out79 := by decide +kernel

end MarkedDeterminantCoverage6
