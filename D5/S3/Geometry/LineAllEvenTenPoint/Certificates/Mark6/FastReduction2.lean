/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction2
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction2.checked40
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out40 : List Schedule := []

theorem checked40 : fastSearch 6 11 [3, 1, 4, 0, 6, 5, 2, 7] = out40 := by decide +kernel

def out41 : List Schedule := []

theorem checked41 : fastSearch 6 10 [3, 4, 1, 5, 0, 2, 7, 6] = out41 := by decide +kernel

def out42 : List Schedule := []

theorem checked42 : fastSearch 6 10 [3, 4, 1, 0, 5, 7, 2, 6] = out42 := by decide +kernel

def out43 : List Schedule := []

theorem checked43 : fastSearch 6 10 [3, 1, 4, 5, 0, 7, 2, 6] = out43 := by decide +kernel

theorem next44 : fastNext 6 [3, 1, 4, 0, 5, 2, 7, 6] = [[[3], [1, 4], [0, 5], [2], [7], [6]], [[3], [1, 4], [0], [5], [2, 7], [6]], [[3], [1], [4], [0, 5], [2, 7], [6]]] := by decide +kernel

def out45 : List Schedule := []

theorem checked45 : fastSearch 6 11 [1, 3, 0, 4, 2, 7, 6, 5] = out45 := by decide +kernel

def out46 : List Schedule := []

theorem checked46 : fastSearch 6 11 [3, 1, 4, 0, 2, 7, 6, 5] = out46 := by decide +kernel

def out47 : List Schedule := []

theorem checked47 : fastSearch 6 11 [3, 1, 0, 4, 7, 6, 5, 2] = out47 := by decide +kernel

def out48 : List Schedule := []

theorem checked48 : fastSearch 6 11 [1, 3, 4, 0, 7, 6, 5, 2] = out48 := by decide +kernel

def out49 : List Schedule := []

theorem checked49 : fastSearch 6 11 [3, 1, 4, 0, 7, 6, 5, 2] = out49 := by decide +kernel

theorem next50 : fastNext 6 [1, 3, 0, 4, 2, 5, 6, 7] = [[[1, 3], [0, 4], [2], [5], [6], [7]], [[1, 3], [0], [4], [2, 5], [6], [7]], [[1], [3], [0, 4], [2, 5], [6], [7]], [[1, 3], [0, 4], [2, 5, 6], [7]], [[1, 3], [0, 4], [2, 5], [6, 7]], [[1], [3], [0], [4], [2], [5, 6, 7]], [[1, 3], [0, 4], [2], [5, 6, 7]], [[1, 3], [0], [4], [2, 5, 6, 7]], [[1], [3], [0, 4], [2, 5, 6, 7]], [[1, 3], [0, 4], [2, 5, 6, 7]]] := by decide +kernel

def out51 : List Schedule := []

theorem checked51 : fastSearch 6 11 [3, 1, 2, 0, 5, 4, 6, 7] = out51 := by decide +kernel

def out52 : List Schedule := []

theorem checked52 : fastSearch 6 11 [3, 1, 0, 5, 2, 4, 6, 7] = out52 := by decide +kernel

def out53 : List Schedule := []

theorem checked53 : fastSearch 6 11 [1, 3, 5, 2, 0, 4, 6, 7] = out53 := by decide +kernel

def out54 : List Schedule := []

theorem checked54 : fastSearch 6 11 [1, 3, 5, 2, 0, 6, 4, 7] = out54 := by decide +kernel

def out55 : List Schedule := []

theorem checked55 : fastSearch 6 10 [5, 3, 1, 2, 0, 4, 7, 6] = out55 := by decide +kernel

def out56 : List Schedule := []

theorem checked56 : fastSearch 6 10 [3, 1, 5, 2, 4, 0, 7, 6] = out56 := by decide +kernel

def out57 : List Schedule := []

theorem checked57 : fastSearch 6 10 [1, 5, 3, 2, 4, 0, 7, 6] = out57 := by decide +kernel

def out58 : List Schedule := []

theorem checked58 : fastSearch 6 10 [3, 1, 5, 2, 0, 7, 4, 6] = out58 := by decide +kernel

def out59 : List Schedule := []

theorem checked59 : fastSearch 6 10 [1, 5, 3, 2, 0, 7, 4, 6] = out59 := by decide +kernel

end MarkedDeterminantCoverage6
