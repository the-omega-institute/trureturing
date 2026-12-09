/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction2
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction2.checked40
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out40 : List Schedule := []

theorem checked40 : fastSearch 2 12 [0, 3, 2, 1, 4, 7, 6, 5] = out40 := by decide +kernel

def out41 : List Schedule := []

theorem checked41 : fastSearch 2 12 [3, 0, 2, 4, 1, 7, 6, 5] = out41 := by decide +kernel

def out42 : List Schedule := []

theorem checked42 : fastSearch 2 12 [0, 3, 2, 7, 6, 5, 4, 1] = out42 := by decide +kernel

theorem next43 : fastNext 2 [0, 3, 2, 1, 4, 5, 6, 7] = [[[0, 3], [2], [1, 4], [5], [6], [7]], [[0, 3], [2], [1], [4, 5], [6], [7]], [[0], [3], [2], [1, 4, 5], [6], [7]], [[0, 3], [2], [1], [4], [5, 6], [7]], [[0], [3], [2], [1, 4], [5, 6], [7]], [[0], [3], [2], [1], [4, 5, 6], [7]], [[0, 3], [2], [1], [4], [5], [6, 7]], [[0], [3], [2], [1, 4], [5], [6, 7]], [[0], [3], [2], [1], [4, 5], [6, 7]], [[0, 3], [2], [1, 4, 5], [6, 7]], [[0], [3], [2], [1], [4], [5, 6, 7]], [[0, 3], [2], [1, 4], [5, 6, 7]], [[0], [3], [2], [1, 4, 5, 6, 7]]] := by decide +kernel

def out44 : List Schedule := []

theorem checked44 : fastSearch 2 11 [4, 1, 2, 3, 0, 5, 6, 7] = out44 := by decide +kernel

def out45 : List Schedule := []

theorem checked45 : fastSearch 2 11 [4, 1, 2, 0, 5, 3, 6, 7] = out45 := by decide +kernel

def out46 : List Schedule := []

theorem checked46 : fastSearch 2 11 [1, 4, 2, 5, 3, 0, 6, 7] = out46 := by decide +kernel

def out47 : List Schedule := []

theorem checked47 : fastSearch 2 11 [4, 1, 2, 0, 3, 6, 5, 7] = out47 := by decide +kernel

def out48 : List Schedule := []

theorem checked48 : fastSearch 2 11 [1, 4, 2, 3, 0, 6, 5, 7] = out48 := by decide +kernel

def out49 : List Schedule := []

theorem checked49 : fastSearch 2 11 [1, 4, 2, 0, 6, 5, 3, 7] = out49 := by decide +kernel

def out50 : List Schedule := []

theorem checked50 : fastSearch 2 11 [4, 1, 2, 0, 3, 5, 7, 6] = out50 := by decide +kernel

def out51 : List Schedule := []

theorem checked51 : fastSearch 2 11 [1, 4, 2, 3, 0, 5, 7, 6] = out51 := by decide +kernel

def out52 : List Schedule := []

theorem checked52 : fastSearch 2 10 [4, 1, 2, 5, 0, 3, 7, 6] = out52 := by decide +kernel

def out53 : List Schedule := []

theorem checked53 : fastSearch 2 10 [4, 1, 2, 0, 5, 7, 3, 6] = out53 := by decide +kernel

def out54 : List Schedule := []

theorem checked54 : fastSearch 2 10 [1, 4, 2, 5, 0, 7, 3, 6] = out54 := by decide +kernel

theorem next55 : fastNext 2 [1, 4, 2, 0, 5, 3, 7, 6] = [[[1, 4], [2], [0, 5], [3], [7], [6]], [[1, 4], [2], [0], [5], [3, 7], [6]], [[1], [4], [2], [0, 5], [3, 7], [6]]] := by decide +kernel

def out56 : List Schedule := []

theorem checked56 : fastSearch 2 11 [4, 1, 2, 5, 3, 0, 7, 6] = out56 := by decide +kernel

def out57 : List Schedule := []

theorem checked57 : fastSearch 2 11 [1, 4, 2, 0, 3, 7, 6, 5] = out57 := by decide +kernel

def out58 : List Schedule := []

theorem checked58 : fastSearch 2 11 [4, 1, 2, 3, 0, 7, 6, 5] = out58 := by decide +kernel

def out59 : List Schedule := []

theorem checked59 : fastSearch 2 11 [1, 4, 2, 7, 6, 5, 3, 0] = out59 := by decide +kernel

end MarkedDeterminantCoverage2
