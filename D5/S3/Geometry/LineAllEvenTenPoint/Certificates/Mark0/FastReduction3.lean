/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction3
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction3.checked60
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out60 : List Schedule := []

theorem checked60 : fastSearch 0 10 [0, 5, 4, 2, 1, 6, 3, 7] = out60 := by decide +kernel

def out61 : List Schedule := []

theorem checked61 : fastSearch 0 9 [0, 4, 6, 5, 2, 1, 3, 7] = out61 := by decide +kernel

def out62 : List Schedule := []

theorem checked62 : fastSearch 0 9 [4, 0, 6, 5, 2, 1, 3, 7] = out62 := by decide +kernel

def out63 : List Schedule := []

theorem checked63 : fastSearch 0 9 [0, 4, 5, 2, 6, 3, 1, 7] = out63 := by decide +kernel

def out64 : List Schedule := []

theorem checked64 : fastSearch 0 9 [0, 4, 2, 6, 5, 3, 1, 7] = out64 := by decide +kernel

def out65 : List Schedule := []

theorem checked65 : fastSearch 0 9 [0, 4, 5, 2, 6, 1, 7, 3] = out65 := by decide +kernel

def out66 : List Schedule := []

theorem checked66 : fastSearch 0 9 [0, 4, 2, 6, 5, 1, 7, 3] = out66 := by decide +kernel

def out67 : List Schedule := []

theorem checked67 : fastSearch 0 9 [0, 4, 2, 5, 6, 7, 3, 1] = out67 := by decide +kernel

def out68 : List Schedule := []

theorem checked68 : fastSearch 0 9 [4, 0, 2, 5, 6, 7, 3, 1] = out68 := by decide +kernel

def out69 : List Schedule := []

theorem checked69 : fastSearch 0 9 [0, 4, 6, 5, 2, 7, 3, 1] = out69 := by decide +kernel

def out70 : List Schedule := []

theorem checked70 : fastSearch 0 9 [4, 0, 6, 5, 2, 7, 3, 1] = out70 := by decide +kernel

theorem next71 : fastNext 0 [0, 4, 2, 5, 6, 1, 3, 7] = [[[0], [4], [2, 5, 6], [1], [3], [7]], [[0, 4], [2, 5, 6], [1], [3], [7]], [[0], [4], [2, 5], [6], [1, 3], [7]], [[0], [4], [2], [5, 6], [1, 3], [7]], [[0], [4], [2, 5], [6], [1], [3, 7]], [[0], [4], [2], [5, 6], [1], [3, 7]], [[0], [4], [2], [5], [6], [1, 3, 7]], [[0, 4], [2], [5], [6], [1, 3, 7]], [[0], [4], [2, 5, 6], [1, 3, 7]], [[0, 4], [2, 5, 6], [1, 3, 7]]] := by decide +kernel

def out72 : List Schedule := []

theorem checked72 : fastSearch 0 10 [0, 2, 5, 4, 6, 1, 3, 7] = out72 := by decide +kernel

def out73 : List Schedule := []

theorem checked73 : fastSearch 0 10 [5, 4, 2, 0, 6, 1, 3, 7] = out73 := by decide +kernel

def out74 : List Schedule := []

theorem checked74 : fastSearch 0 10 [0, 2, 5, 4, 1, 6, 7, 3] = out74 := by decide +kernel

def out75 : List Schedule := []

theorem checked75 : fastSearch 0 10 [5, 4, 2, 0, 1, 6, 7, 3] = out75 := by decide +kernel

def out76 : List Schedule := []

theorem checked76 : fastSearch 0 9 [0, 5, 4, 2, 6, 1, 7, 3] = out76 := by decide +kernel

def out77 : List Schedule := []

theorem checked77 : fastSearch 0 9 [0, 2, 6, 5, 4, 1, 7, 3] = out77 := by decide +kernel

def out78 : List Schedule := []

theorem checked78 : fastSearch 0 9 [2, 0, 6, 5, 4, 1, 7, 3] = out78 := by decide +kernel

def out79 : List Schedule := []

theorem checked79 : fastSearch 0 9 [6, 5, 4, 2, 0, 1, 7, 3] = out79 := by decide +kernel

end MarkedDeterminantCoverage0
