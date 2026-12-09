/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction2
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction2.checked40
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out40 : List Schedule := []

theorem checked40 : fastSearch 0 12 [0, 3, 2, 7, 6, 5, 4, 1] = out40 := by decide +kernel

def out41 : List Schedule := []

theorem checked41 : fastSearch 0 12 [3, 0, 2, 7, 6, 5, 4, 1] = out41 := by decide +kernel

theorem next42 : fastNext 0 [0, 3, 2, 1, 4, 5, 6, 7] = [[[0], [3], [2], [1, 4, 5], [6], [7]], [[0, 3], [2], [1, 4, 5], [6], [7]], [[0], [3], [2], [1, 4], [5, 6], [7]], [[0], [3], [2], [1], [4, 5, 6], [7]], [[0, 3], [2], [1], [4, 5, 6], [7]], [[0, 3], [2], [1, 4, 5, 6], [7]], [[0], [3], [2], [1, 4], [5], [6, 7]], [[0], [3], [2], [1], [4, 5], [6, 7]], [[0], [3], [2], [1], [4], [5, 6, 7]], [[0, 3], [2], [1], [4], [5, 6, 7]], [[0, 3], [2], [1], [4, 5, 6, 7]], [[0], [3], [2], [1, 4, 5, 6, 7]], [[0, 3], [2], [1, 4, 5, 6, 7]]] := by decide +kernel

def out43 : List Schedule := []

theorem checked43 : fastSearch 0 10 [0, 4, 5, 2, 3, 1, 6, 7] = out43 := by decide +kernel

def out44 : List Schedule := []

theorem checked44 : fastSearch 0 10 [0, 4, 5, 2, 1, 6, 3, 7] = out44 := by decide +kernel

def out45 : List Schedule := []

theorem checked45 : fastSearch 0 10 [0, 4, 2, 5, 6, 3, 1, 7] = out45 := by decide +kernel

def out46 : List Schedule := []

theorem checked46 : fastSearch 0 10 [4, 0, 2, 5, 6, 3, 1, 7] = out46 := by decide +kernel

def out47 : List Schedule := []

theorem checked47 : fastSearch 0 10 [0, 4, 5, 2, 1, 3, 7, 6] = out47 := by decide +kernel

def out48 : List Schedule := []

theorem checked48 : fastSearch 0 10 [0, 4, 2, 5, 3, 1, 7, 6] = out48 := by decide +kernel

def out49 : List Schedule := []

theorem checked49 : fastSearch 0 10 [4, 0, 5, 2, 3, 1, 7, 6] = out49 := by decide +kernel

def out50 : List Schedule := []

theorem checked50 : fastSearch 0 10 [0, 4, 2, 5, 1, 7, 6, 3] = out50 := by decide +kernel

def out51 : List Schedule := []

theorem checked51 : fastSearch 0 10 [4, 0, 2, 5, 1, 7, 6, 3] = out51 := by decide +kernel

def out52 : List Schedule := []

theorem checked52 : fastSearch 0 10 [4, 0, 2, 5, 7, 6, 3, 1] = out52 := by decide +kernel

def out53 : List Schedule := []

theorem checked53 : fastSearch 0 10 [4, 0, 5, 2, 7, 6, 3, 1] = out53 := by decide +kernel

theorem next54 : fastNext 0 [0, 4, 2, 5, 1, 3, 6, 7] = [[[0], [4], [2, 5], [1, 3], [6], [7]], [[0], [4], [2, 5], [1], [3, 6], [7]], [[0], [4], [2], [5], [1, 3, 6], [7]], [[0, 4], [2], [5], [1, 3, 6], [7]], [[0], [4], [2, 5], [1], [3], [6, 7]], [[0], [4], [2], [5], [1, 3], [6, 7]], [[0, 4], [2, 5], [1, 3], [6, 7]], [[0], [4], [2], [5], [1], [3, 6, 7]], [[0, 4], [2], [5], [1], [3, 6, 7]], [[0, 4], [2], [5], [1, 3, 6, 7]], [[0, 4], [2, 5], [1, 3, 6, 7]]] := by decide +kernel

def out55 : List Schedule := []

theorem checked55 : fastSearch 0 10 [0, 4, 2, 6, 5, 1, 3, 7] = out55 := by decide +kernel

def out56 : List Schedule := []

theorem checked56 : fastSearch 0 10 [4, 0, 2, 6, 5, 1, 3, 7] = out56 := by decide +kernel

def out57 : List Schedule := []

theorem checked57 : fastSearch 0 10 [0, 4, 2, 5, 1, 6, 7, 3] = out57 := by decide +kernel

def out58 : List Schedule := []

theorem checked58 : fastSearch 0 10 [0, 4, 2, 1, 6, 5, 7, 3] = out58 := by decide +kernel

theorem next59 : fastNext 0 [0, 4, 2, 1, 5, 6, 3, 7] = [[[0], [4], [2], [1, 5, 6], [3], [7]], [[0, 4], [2], [1, 5, 6], [3], [7]], [[0], [4], [2], [1, 5], [6], [3, 7]], [[0], [4], [2], [1], [5, 6], [3, 7]]] := by decide +kernel

end MarkedDeterminantCoverage0
