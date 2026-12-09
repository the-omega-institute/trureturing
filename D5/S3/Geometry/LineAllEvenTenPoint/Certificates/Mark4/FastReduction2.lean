/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction2
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction2.checked40
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out40 : List Schedule := [[[[1, 3, 5], [6], [4], [0], [7], [2]], [[5], [3], [1, 6], [4], [0, 7], [2]], [[5], [3], [6], [1, 4, 7], [0], [2]], [[5], [3, 6], [7], [4], [1], [0, 2]], [[5], [6], [3, 7], [4], [1, 2], [0]], [[5, 6, 7], [3, 4], [2], [1], [0]]], [[[1, 3, 5], [6], [4], [0], [7], [2]], [[5], [3], [1, 6], [4], [0, 7], [2]], [[5], [3, 6], [1], [4], [7], [0, 2]], [[5], [6], [3], [1, 4, 7], [2], [0]], [[5], [6], [3, 7], [4], [1, 2], [0]], [[5, 6, 7], [3, 4], [2], [1], [0]]], [[[1, 3, 5], [6], [4], [0], [7], [2]], [[5], [3], [1, 6], [4], [0, 7], [2]], [[5], [3, 6], [1, 4, 7], [0, 2]], [[5], [6], [3, 7], [4], [1, 2], [0]], [[5, 6, 7], [3, 4], [2], [1], [0]]], [[[1], [3, 5], [6], [4], [0, 7], [2]], [[1, 5], [3], [6], [4], [7], [0, 2]], [[5], [1, 3, 6], [4], [7], [2], [0]], [[5], [6], [3], [1, 4, 7], [2], [0]], [[5], [6], [3, 7], [4], [1, 2], [0]], [[5, 6, 7], [3, 4], [2], [1], [0]]]]

theorem checked40 : fastSearch 4 9 [1, 3, 5, 6, 4, 0, 7, 2] = out40 := by decide +kernel

def out41 : List Schedule := [[[[5], [3], [1, 6], [4], [0, 7], [2]], [[5], [3], [6], [1, 4, 7], [0], [2]], [[5], [3, 6], [7], [4], [1], [0, 2]], [[5], [6], [3, 7], [4], [1, 2], [0]], [[5, 6, 7], [3, 4], [2], [1], [0]]], [[[5], [3], [1, 6], [4], [0, 7], [2]], [[5], [3, 6], [1], [4], [7], [0, 2]], [[5], [6], [3], [1, 4, 7], [2], [0]], [[5], [6], [3, 7], [4], [1, 2], [0]], [[5, 6, 7], [3, 4], [2], [1], [0]]], [[[5], [3], [1, 6], [4], [0, 7], [2]], [[5], [3, 6], [1, 4, 7], [0, 2]], [[5], [6], [3, 7], [4], [1, 2], [0]], [[5, 6, 7], [3, 4], [2], [1], [0]]]]

theorem checked41 : fastSearch 4 9 [5, 3, 1, 6, 4, 0, 7, 2] = out41 := by decide +kernel

def out42 : List Schedule := []

theorem checked42 : fastSearch 4 9 [3, 1, 5, 0, 4, 7, 6, 2] = out42 := by decide +kernel

def out43 : List Schedule := [[[[1], [5], [3], [0, 4, 7], [6], [2]], [[1, 5], [3, 7], [4], [0], [6], [2]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [5], [3], [0, 4, 7], [6], [2]], [[1], [5], [3, 7], [4], [0, 6], [2]], [[1, 5, 7], [3], [4], [6], [0], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked43 : fastSearch 4 9 [1, 5, 3, 0, 4, 7, 6, 2] = out43 := by decide +kernel

def out44 : List Schedule := []

theorem checked44 : fastSearch 4 9 [5, 3, 1, 0, 7, 6, 4, 2] = out44 := by decide +kernel

def out45 : List Schedule := []

theorem checked45 : fastSearch 4 9 [3, 1, 5, 7, 6, 4, 0, 2] = out45 := by decide +kernel

def out46 : List Schedule := []

theorem checked46 : fastSearch 4 9 [1, 5, 3, 7, 6, 4, 0, 2] = out46 := by decide +kernel

def out47 : List Schedule := []

theorem checked47 : fastSearch 4 9 [5, 3, 1, 7, 6, 4, 0, 2] = out47 := by decide +kernel

theorem next48 : fastNext 4 [1, 3, 5, 0, 4, 6, 7, 2] = [[[1, 3, 5], [0], [4], [6], [7], [2]], [[1, 3, 5], [0, 4], [6], [7], [2]], [[1, 3, 5], [0], [4, 6], [7], [2]], [[1], [3], [5], [0, 4, 6], [7], [2]], [[1, 3, 5], [0, 4, 6], [7], [2]], [[1, 3], [5], [0], [4], [6, 7], [2]], [[1], [3, 5], [0], [4], [6, 7], [2]], [[1, 3, 5], [0], [4, 6, 7], [2]], [[1, 3], [5], [0, 4, 6, 7], [2]], [[1], [3, 5], [0, 4, 6, 7], [2]], [[1, 3, 5], [0, 4, 6, 7], [2]]] := by decide +kernel

def out49 : List Schedule := []

theorem checked49 : fastSearch 4 10 [3, 1, 5, 0, 6, 4, 7, 2] = out49 := by decide +kernel

theorem next50 : fastNext 4 [1, 3, 0, 5, 4, 6, 2, 7] = [[[1, 3], [0, 5], [4], [6], [2], [7]], [[1, 3], [0], [5], [4], [6], [2, 7]], [[1], [3], [0, 5], [4], [6], [2, 7]], [[1, 3], [0, 5], [4, 6], [2, 7]]] := by decide +kernel

def out51 : List Schedule := []

theorem checked51 : fastSearch 4 10 [1, 0, 5, 6, 4, 3, 2, 7] = out51 := by decide +kernel

def out52 : List Schedule := [[[[1], [5], [0, 3], [4], [6, 7], [2]], [[1], [5], [3], [0, 4, 7], [6], [2]], [[1, 5], [3, 7], [4], [0], [6], [2]], [[5], [1, 7], [3], [4], [0, 6], [2]], [[5, 7], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]], [[[1], [5], [0, 3], [4], [6, 7], [2]], [[1], [5], [3], [0, 4, 7], [6], [2]], [[1], [5], [3, 7], [4], [0, 6], [2]], [[1, 5, 7], [3], [4], [6], [0], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked52 : fastSearch 4 10 [1, 5, 0, 3, 4, 6, 7, 2] = out52 := by decide +kernel

def out53 : List Schedule := []

theorem checked53 : fastSearch 4 10 [1, 5, 0, 6, 4, 3, 7, 2] = out53 := by decide +kernel

theorem next54 : fastNext 4 [1, 0, 5, 3, 4, 6, 2, 7] = [[[1], [0], [5], [3, 4, 6], [2], [7]], [[1], [0, 5], [3], [4], [6], [2, 7]], [[1], [0, 5], [3, 4, 6], [2, 7]]] := by decide +kernel

def out55 : List Schedule := []

theorem checked55 : fastSearch 4 10 [3, 1, 5, 0, 4, 2, 7, 6] = out55 := by decide +kernel

def out56 : List Schedule := []

theorem checked56 : fastSearch 4 10 [3, 1, 0, 5, 4, 7, 2, 6] = out56 := by decide +kernel

def out57 : List Schedule := []

theorem checked57 : fastSearch 4 9 [5, 3, 1, 0, 4, 7, 2, 6] = out57 := by decide +kernel

def out58 : List Schedule := []

theorem checked58 : fastSearch 4 9 [5, 3, 1, 4, 0, 7, 2, 6] = out58 := by decide +kernel

def out59 : List Schedule := []

theorem checked59 : fastSearch 4 9 [5, 3, 1, 0, 7, 4, 2, 6] = out59 := by decide +kernel

end MarkedDeterminantCoverage4
