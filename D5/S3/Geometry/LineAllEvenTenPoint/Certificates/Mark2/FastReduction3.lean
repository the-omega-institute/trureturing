/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction3
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction3.next60
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next60 : fastNext 2 [1, 4, 2, 0, 3, 5, 6, 7] = [[[1, 4], [2], [0, 3], [5], [6], [7]], [[1, 4], [2], [0], [3, 5], [6], [7]], [[1], [4], [2], [0, 3, 5], [6], [7]], [[1, 4], [2], [0], [3], [5, 6], [7]], [[1], [4], [2], [0, 3], [5, 6], [7]], [[1], [4], [2], [0], [3, 5, 6], [7]], [[1, 4], [2], [0], [3], [5], [6, 7]], [[1], [4], [2], [0, 3], [5], [6, 7]], [[1], [4], [2], [0], [3, 5], [6, 7]], [[1, 4], [2], [0, 3, 5], [6, 7]], [[1], [4], [2], [0], [3], [5, 6, 7]], [[1, 4], [2], [0, 3], [5, 6, 7]], [[1], [4], [2], [0, 3, 5, 6, 7]]] := by decide +kernel

def out61 : List Schedule := []

theorem checked61 : fastSearch 2 12 [1, 0, 2, 4, 6, 5, 3, 7] = out61 := by decide +kernel

def out62 : List Schedule := []

theorem checked62 : fastSearch 2 11 [1, 2, 6, 4, 0, 5, 3, 7] = out62 := by decide +kernel

def out63 : List Schedule := []

theorem checked63 : fastSearch 2 11 [2, 1, 6, 4, 0, 5, 3, 7] = out63 := by decide +kernel

def out64 : List Schedule := []

theorem checked64 : fastSearch 2 11 [1, 2, 4, 0, 6, 5, 7, 3] = out64 := by decide +kernel

def out65 : List Schedule := []

theorem checked65 : fastSearch 2 11 [1, 2, 0, 6, 4, 5, 7, 3] = out65 := by decide +kernel

theorem next66 : fastNext 2 [1, 2, 0, 4, 6, 5, 3, 7] = [[[1], [2], [0, 4, 6], [5], [3], [7]], [[1, 2], [0, 4, 6], [5], [3], [7]], [[1], [2], [0, 4], [6], [5], [3, 7]], [[1], [2], [0], [4, 6], [5], [3, 7]]] := by decide +kernel

def out67 : List Schedule := []

theorem checked67 : fastSearch 2 12 [1, 0, 4, 2, 6, 5, 3, 7] = out67 := by decide +kernel

def out68 : List Schedule := []

theorem checked68 : fastSearch 2 12 [1, 4, 2, 0, 6, 5, 3, 7] = out68 := by decide +kernel

def out69 : List Schedule := []

theorem checked69 : fastSearch 2 10 [1, 5, 2, 0, 4, 7, 3, 6] = out69 := by decide +kernel

def out70 : List Schedule := []

theorem checked70 : fastSearch 2 10 [1, 0, 2, 5, 7, 4, 6, 3] = out70 := by decide +kernel

def out71 : List Schedule := []

theorem checked71 : fastSearch 2 10 [1, 5, 2, 0, 7, 4, 6, 3] = out71 := by decide +kernel

theorem next72 : fastNext 2 [1, 0, 2, 5, 4, 7, 3, 6] = [[[1], [0, 2, 5], [4], [7], [3], [6]], [[1], [0], [2], [5], [4, 7], [3, 6]], [[1], [0, 2, 5], [4, 7], [3, 6]]] := by decide +kernel

def out73 : List Schedule := []

theorem checked73 : fastSearch 2 11 [1, 5, 4, 2, 0, 7, 3, 6] = out73 := by decide +kernel

theorem next74 : fastNext 2 [1, 0, 2, 4, 5, 3, 7, 6] = [[[1], [0, 2, 4], [5], [3], [7], [6]], [[1], [0], [2], [4, 5], [3, 7], [6]], [[1], [0, 2, 4, 5], [3, 7], [6]]] := by decide +kernel

def out75 : List Schedule := []

theorem checked75 : fastSearch 2 11 [4, 1, 2, 5, 0, 3, 7, 6] = out75 := by decide +kernel

def out76 : List Schedule := []

theorem checked76 : fastSearch 2 11 [4, 1, 2, 0, 5, 7, 3, 6] = out76 := by decide +kernel

def out77 : List Schedule := []

theorem checked77 : fastSearch 2 11 [1, 4, 2, 5, 0, 7, 3, 6] = out77 := by decide +kernel

theorem next78 : fastNext 2 [1, 4, 2, 0, 5, 3, 7, 6] = [[[1, 4], [2], [0, 5], [3], [7], [6]], [[1, 4], [2], [0], [5], [3, 7], [6]], [[1], [4], [2], [0, 5], [3, 7], [6]]] := by decide +kernel

def out79 : List Schedule := []

theorem checked79 : fastSearch 2 12 [1, 0, 2, 4, 3, 7, 6, 5] = out79 := by decide +kernel

end MarkedDeterminantCoverage2
