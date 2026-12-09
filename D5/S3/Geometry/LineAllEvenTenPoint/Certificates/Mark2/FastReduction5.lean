/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction5
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction5.checked100
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out100 : List Schedule := []

theorem checked100 : fastSearch 2 10 [1, 5, 2, 3, 0, 6, 7, 4] = out100 := by decide +kernel

def out101 : List Schedule := []

theorem checked101 : fastSearch 2 10 [1, 5, 2, 0, 6, 3, 7, 4] = out101 := by decide +kernel

def out102 : List Schedule := []

theorem checked102 : fastSearch 2 10 [5, 1, 2, 6, 3, 0, 7, 4] = out102 := by decide +kernel

theorem next103 : fastNext 2 [1, 5, 2, 0, 3, 6, 4, 7] = [[[1, 5], [2], [0, 3], [6], [4], [7]], [[1, 5], [2], [0], [3, 6], [4], [7]], [[1], [5], [2], [0, 3, 6], [4], [7]], [[1, 5], [2], [0], [3], [6], [4, 7]], [[1], [5], [2], [0, 3], [6], [4, 7]], [[1], [5], [2], [0], [3, 6], [4, 7]], [[1, 5], [2], [0, 3, 6], [4, 7]]] := by decide +kernel

def out104 : List Schedule := []

theorem checked104 : fastSearch 2 10 [1, 0, 2, 6, 5, 7, 3, 4] = out104 := by decide +kernel

def out105 : List Schedule := [[[[1, 6], [5], [2], [0, 7], [3], [4]], [[6], [1], [5], [2, 7], [0, 3, 4]], [[6], [1, 5, 7], [2, 4], [3], [0]], [[6, 7], [5], [1, 4], [2], [3], [0]], [[7], [6], [5], [4], [1, 2, 3], [0]]]]

theorem checked105 : fastSearch 2 10 [1, 6, 5, 2, 0, 7, 3, 4] = out105 := by decide +kernel

theorem next106 : fastNext 2 [1, 0, 2, 5, 6, 3, 7, 4] = [[[1], [0, 2, 5], [6], [3], [7], [4]], [[1], [0], [2], [5, 6], [3, 7], [4]], [[1], [0, 2, 5, 6], [3, 7], [4]]] := by decide +kernel

def out107 : List Schedule := []

theorem checked107 : fastSearch 2 11 [1, 5, 2, 0, 6, 3, 7, 4] = out107 := by decide +kernel

theorem next108 : fastNext 2 [1, 0, 2, 5, 3, 6, 4, 7] = [[[1], [0, 2, 5], [3], [6], [4], [7]], [[1], [0], [2], [5], [3, 6], [4, 7]], [[1], [0, 2, 5], [3, 6], [4, 7]]] := by decide +kernel

def out109 : List Schedule := []

theorem checked109 : fastSearch 2 12 [1, 5, 3, 2, 0, 6, 4, 7] = out109 := by decide +kernel

def out110 : List Schedule := []

theorem checked110 : fastSearch 2 10 [5, 1, 2, 3, 0, 4, 7, 6] = out110 := by decide +kernel

def out111 : List Schedule := []

theorem checked111 : fastSearch 2 10 [5, 1, 2, 0, 4, 3, 7, 6] = out111 := by decide +kernel

def out112 : List Schedule := []

theorem checked112 : fastSearch 2 10 [1, 5, 2, 4, 3, 0, 7, 6] = out112 := by decide +kernel

def out113 : List Schedule := []

theorem checked113 : fastSearch 2 10 [5, 1, 2, 0, 3, 7, 4, 6] = out113 := by decide +kernel

def out114 : List Schedule := []

theorem checked114 : fastSearch 2 10 [1, 5, 2, 3, 0, 7, 4, 6] = out114 := by decide +kernel

def out115 : List Schedule := []

theorem checked115 : fastSearch 2 10 [1, 5, 2, 0, 7, 4, 3, 6] = out115 := by decide +kernel

theorem next116 : fastNext 2 [1, 5, 2, 0, 3, 4, 7, 6] = [[[1, 5], [2], [0, 3], [4], [7], [6]], [[1, 5], [2], [0], [3, 4], [7], [6]], [[1], [5], [2], [0, 3, 4], [7], [6]], [[1, 5], [2], [0], [3], [4, 7], [6]], [[1], [5], [2], [0, 3], [4, 7], [6]], [[1], [5], [2], [0], [3, 4, 7], [6]]] := by decide +kernel

def out117 : List Schedule := []

theorem checked117 : fastSearch 2 11 [1, 0, 2, 5, 7, 4, 3, 6] = out117 := by decide +kernel

def out118 : List Schedule := []

theorem checked118 : fastSearch 2 11 [1, 2, 0, 5, 7, 4, 3, 6] = out118 := by decide +kernel

def out119 : List Schedule := []

theorem checked119 : fastSearch 2 11 [1, 0, 5, 2, 7, 4, 3, 6] = out119 := by decide +kernel

end MarkedDeterminantCoverage2
