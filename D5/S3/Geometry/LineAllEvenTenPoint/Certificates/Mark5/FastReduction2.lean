/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction2
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction2.checked40
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out40 : List Schedule := []

theorem checked40 : fastSearch 5 9 [4, 3, 1, 0, 7, 5, 2, 6] = out40 := by decide +kernel

def out41 : List Schedule := [[[[3], [1, 4, 7], [0, 5], [2], [6]], [[3], [7], [4], [1, 5], [0, 2, 6]], [[3, 7], [4], [5], [1, 6], [2], [0]], [[7], [3, 4, 5, 6], [1, 2], [0]]]]

theorem checked41 : fastSearch 5 9 [3, 1, 4, 7, 0, 5, 2, 6] = out41 := by decide +kernel

def out42 : List Schedule := []

theorem checked42 : fastSearch 5 9 [1, 4, 3, 7, 0, 5, 2, 6] = out42 := by decide +kernel

def out43 : List Schedule := []

theorem checked43 : fastSearch 5 9 [3, 1, 4, 0, 7, 5, 6, 2] = out43 := by decide +kernel

def out44 : List Schedule := []

theorem checked44 : fastSearch 5 9 [1, 4, 3, 0, 7, 5, 6, 2] = out44 := by decide +kernel

def out45 : List Schedule := []

theorem checked45 : fastSearch 5 9 [1, 3, 4, 7, 0, 5, 6, 2] = out45 := by decide +kernel

def out46 : List Schedule := []

theorem checked46 : fastSearch 5 9 [4, 3, 1, 7, 0, 5, 6, 2] = out46 := by decide +kernel

theorem next47 : fastNext 5 [1, 3, 4, 0, 7, 5, 2, 6] = [[[1, 3, 4], [0], [7], [5], [2], [6]], [[1, 3], [4], [0, 7], [5], [2], [6]], [[1], [3, 4], [0, 7], [5], [2], [6]], [[1, 3], [4], [0], [7], [5], [2, 6]], [[1], [3, 4], [0], [7], [5], [2, 6]], [[1], [3], [4], [0, 7], [5], [2, 6]], [[1, 3, 4], [0, 7], [5], [2, 6]]] := by decide +kernel

def out48 : List Schedule := []

theorem checked48 : fastSearch 5 10 [4, 3, 1, 0, 7, 5, 2, 6] = out48 := by decide +kernel

def out49 : List Schedule := []

theorem checked49 : fastSearch 5 10 [3, 1, 4, 7, 5, 2, 0, 6] = out49 := by decide +kernel

def out50 : List Schedule := []

theorem checked50 : fastSearch 5 10 [1, 4, 3, 7, 5, 2, 0, 6] = out50 := by decide +kernel

def out51 : List Schedule := []

theorem checked51 : fastSearch 5 10 [4, 3, 1, 7, 5, 2, 0, 6] = out51 := by decide +kernel

theorem next52 : fastNext 5 [1, 3, 4, 0, 2, 5, 7, 6] = [[[1, 3, 4], [0], [2], [5], [7], [6]], [[1, 3], [4], [0, 2], [5], [7], [6]], [[1], [3, 4], [0, 2], [5], [7], [6]], [[1, 3, 4], [0], [2, 5], [7], [6]], [[1, 3, 4], [0, 2, 5], [7], [6]], [[1, 3, 4], [0], [2], [5, 7], [6]], [[1], [3], [4], [0], [2, 5, 7], [6]], [[1, 3, 4], [0], [2, 5, 7], [6]], [[1, 3], [4], [0, 2, 5, 7], [6]], [[1], [3, 4], [0, 2, 5, 7], [6]], [[1, 3, 4], [0, 2, 5, 7], [6]]] := by decide +kernel

def out53 : List Schedule := []

theorem checked53 : fastSearch 5 11 [3, 1, 4, 0, 5, 2, 7, 6] = out53 := by decide +kernel

def out54 : List Schedule := []

theorem checked54 : fastSearch 5 11 [3, 1, 4, 0, 2, 7, 6, 5] = out54 := by decide +kernel

def out55 : List Schedule := []

theorem checked55 : fastSearch 5 11 [3, 1, 0, 4, 7, 6, 5, 2] = out55 := by decide +kernel

def out56 : List Schedule := []

theorem checked56 : fastSearch 5 11 [1, 3, 4, 0, 7, 6, 5, 2] = out56 := by decide +kernel

def out57 : List Schedule := []

theorem checked57 : fastSearch 5 11 [3, 1, 4, 0, 7, 6, 5, 2] = out57 := by decide +kernel

theorem next58 : fastNext 5 [1, 3, 0, 4, 2, 5, 6, 7] = [[[1, 3], [0, 4], [2], [5], [6], [7]], [[1], [3], [0], [4], [2, 5, 6], [7]], [[1, 3], [0, 4], [2, 5, 6], [7]], [[1, 3], [0], [4], [2], [5], [6, 7]], [[1], [3], [0, 4], [2], [5], [6, 7]], [[1, 3], [0, 4], [2, 5], [6, 7]], [[1, 3], [0, 4], [2], [5, 6, 7]], [[1, 3], [0], [4], [2, 5, 6, 7]], [[1], [3], [0, 4], [2, 5, 6, 7]], [[1, 3], [0, 4], [2, 5, 6, 7]]] := by decide +kernel

def out59 : List Schedule := []

theorem checked59 : fastSearch 5 11 [1, 3, 0, 6, 2, 5, 4, 7] = out59 := by decide +kernel

end MarkedDeterminantCoverage5
