/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction2
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction2.checked40
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out40 : List Schedule := []

theorem checked40 : fastSearch 7 12 [2, 1, 4, 3, 0, 5, 7, 6] = out40 := by decide +kernel

def out41 : List Schedule := []

theorem checked41 : fastSearch 7 12 [2, 1, 0, 5, 4, 3, 7, 6] = out41 := by decide +kernel

def out42 : List Schedule := []

theorem checked42 : fastSearch 7 12 [2, 1, 5, 4, 3, 0, 7, 6] = out42 := by decide +kernel

def out43 : List Schedule := []

theorem checked43 : fastSearch 7 12 [2, 1, 4, 3, 0, 7, 6, 5] = out43 := by decide +kernel

def out44 : List Schedule := []

theorem checked44 : fastSearch 7 12 [2, 1, 3, 0, 7, 6, 5, 4] = out44 := by decide +kernel

def out45 : List Schedule := []

theorem checked45 : fastSearch 7 12 [2, 1, 0, 7, 6, 5, 4, 3] = out45 := by decide +kernel

def out46 : List Schedule := []

theorem checked46 : fastSearch 7 12 [2, 1, 7, 6, 5, 4, 3, 0] = out46 := by decide +kernel

theorem next47 : fastNext 7 [2, 1, 0, 3, 4, 5, 6, 7] = [[[2], [1], [0, 3, 4], [5], [6], [7]], [[2], [1], [0, 3], [4, 5], [6], [7]], [[2], [1], [0], [3, 4, 5], [6], [7]], [[2], [1], [0, 3], [4], [5, 6], [7]], [[2], [1], [0], [3, 4], [5, 6], [7]], [[2], [1], [0], [3], [4, 5, 6], [7]], [[2], [1], [0, 3, 4, 5, 6], [7]], [[2], [1], [0, 3, 4], [5], [6, 7]], [[2], [1], [0], [3, 4, 5], [6, 7]], [[2], [1], [0, 3, 4, 5], [6, 7]], [[2], [1], [0, 3, 4], [5, 6, 7]], [[2], [1], [0, 3], [4, 5, 6, 7]], [[2], [1], [0], [3, 4, 5, 6, 7]], [[2], [1], [0, 3, 4, 5, 6, 7]]] := by decide +kernel

def out48 : List Schedule := []

theorem checked48 : fastSearch 7 10 [3, 4, 1, 2, 0, 5, 6, 7] = out48 := by decide +kernel

def out49 : List Schedule := []

theorem checked49 : fastSearch 7 10 [3, 4, 1, 0, 5, 2, 6, 7] = out49 := by decide +kernel

def out50 : List Schedule := []

theorem checked50 : fastSearch 7 10 [3, 1, 4, 5, 2, 0, 6, 7] = out50 := by decide +kernel

def out51 : List Schedule := []

theorem checked51 : fastSearch 7 10 [3, 4, 1, 0, 2, 6, 5, 7] = out51 := by decide +kernel

def out52 : List Schedule := []

theorem checked52 : fastSearch 7 10 [3, 1, 4, 2, 0, 6, 5, 7] = out52 := by decide +kernel

def out53 : List Schedule := []

theorem checked53 : fastSearch 7 10 [3, 1, 4, 0, 6, 5, 2, 7] = out53 := by decide +kernel

def out54 : List Schedule := []

theorem checked54 : fastSearch 7 10 [3, 1, 4, 5, 2, 0, 7, 6] = out54 := by decide +kernel

def out55 : List Schedule := []

theorem checked55 : fastSearch 7 10 [3, 4, 1, 2, 0, 7, 6, 5] = out55 := by decide +kernel

def out56 : List Schedule := []

theorem checked56 : fastSearch 7 10 [3, 4, 1, 0, 7, 6, 5, 2] = out56 := by decide +kernel

def out57 : List Schedule := []

theorem checked57 : fastSearch 7 10 [3, 1, 4, 7, 6, 5, 2, 0] = out57 := by decide +kernel

def out58 : List Schedule := []

theorem checked58 : fastSearch 7 10 [3, 4, 1, 7, 6, 5, 2, 0] = out58 := by decide +kernel

theorem next59 : fastNext 7 [3, 1, 4, 0, 2, 5, 6, 7] = [[[3], [1, 4], [0, 2], [5], [6], [7]], [[3], [1, 4], [0], [2, 5], [6], [7]], [[3], [1], [4], [0, 2, 5], [6], [7]], [[3], [1, 4], [0], [2], [5, 6], [7]], [[3], [1], [4], [0, 2], [5, 6], [7]], [[3], [1], [4], [0], [2, 5, 6], [7]], [[3], [1], [4], [0, 2, 5], [6, 7]], [[3], [1, 4], [0, 2], [5, 6, 7]], [[3], [1, 4], [0], [2, 5, 6, 7]], [[3], [1], [4], [0, 2, 5, 6, 7]], [[3], [1, 4], [0, 2, 5, 6, 7]]] := by decide +kernel

end MarkedDeterminantCoverage7
