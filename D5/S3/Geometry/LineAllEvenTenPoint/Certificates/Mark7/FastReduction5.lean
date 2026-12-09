/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction5
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction5.checked100
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out100 : List Schedule := []

theorem checked100 : fastSearch 7 11 [3, 1, 0, 4, 2, 6, 5, 7] = out100 := by decide +kernel

def out101 : List Schedule := []

theorem checked101 : fastSearch 7 10 [4, 3, 1, 0, 2, 6, 5, 7] = out101 := by decide +kernel

def out102 : List Schedule := []

theorem checked102 : fastSearch 7 10 [1, 4, 3, 2, 0, 6, 5, 7] = out102 := by decide +kernel

def out103 : List Schedule := []

theorem checked103 : fastSearch 7 10 [3, 1, 4, 0, 6, 2, 5, 7] = out103 := by decide +kernel

def out104 : List Schedule := []

theorem checked104 : fastSearch 7 10 [1, 4, 3, 0, 6, 2, 5, 7] = out104 := by decide +kernel

def out105 : List Schedule := []

theorem checked105 : fastSearch 7 10 [1, 3, 4, 6, 2, 0, 5, 7] = out105 := by decide +kernel

def out106 : List Schedule := []

theorem checked106 : fastSearch 7 10 [4, 3, 1, 6, 2, 0, 5, 7] = out106 := by decide +kernel

def out107 : List Schedule := []

theorem checked107 : fastSearch 7 10 [4, 3, 1, 0, 2, 6, 7, 5] = out107 := by decide +kernel

def out108 : List Schedule := []

theorem checked108 : fastSearch 7 10 [1, 3, 4, 6, 2, 0, 7, 5] = out108 := by decide +kernel

def out109 : List Schedule := []

theorem checked109 : fastSearch 7 10 [4, 3, 1, 6, 2, 0, 7, 5] = out109 := by decide +kernel

theorem next110 : fastNext 7 [1, 3, 4, 0, 2, 6, 5, 7] = [[[1, 3, 4], [0], [2], [6], [5], [7]], [[1, 3], [4], [0, 2], [6], [5], [7]], [[1], [3, 4], [0, 2], [6], [5], [7]], [[1, 3], [4], [0], [2, 6], [5], [7]], [[1], [3, 4], [0], [2, 6], [5], [7]], [[1], [3], [4], [0, 2, 6], [5], [7]], [[1, 3, 4], [0, 2, 6], [5], [7]], [[1, 3, 4], [0], [2], [6], [5, 7]], [[1], [3], [4], [0, 2, 6], [5, 7]], [[1, 3, 4], [0, 2, 6], [5, 7]]] := by decide +kernel

def out111 : List Schedule := []

theorem checked111 : fastSearch 7 11 [1, 3, 0, 4, 6, 5, 2, 7] = out111 := by decide +kernel

def out112 : List Schedule := []

theorem checked112 : fastSearch 7 11 [3, 1, 4, 0, 6, 5, 2, 7] = out112 := by decide +kernel

def out113 : List Schedule := []

theorem checked113 : fastSearch 7 11 [3, 1, 4, 0, 5, 2, 7, 6] = out113 := by decide +kernel

def out114 : List Schedule := []

theorem checked114 : fastSearch 7 11 [3, 1, 4, 0, 2, 7, 6, 5] = out114 := by decide +kernel

def out115 : List Schedule := []

theorem checked115 : fastSearch 7 11 [3, 1, 0, 4, 7, 6, 5, 2] = out115 := by decide +kernel

def out116 : List Schedule := []

theorem checked116 : fastSearch 7 11 [1, 3, 4, 0, 7, 6, 5, 2] = out116 := by decide +kernel

def out117 : List Schedule := []

theorem checked117 : fastSearch 7 11 [3, 1, 4, 0, 7, 6, 5, 2] = out117 := by decide +kernel

theorem next118 : fastNext 7 [1, 3, 0, 4, 2, 5, 6, 7] = [[[1, 3], [0, 4], [2], [5], [6], [7]], [[1, 3], [0], [4], [2, 5], [6], [7]], [[1], [3], [0, 4], [2, 5], [6], [7]], [[1, 3], [0], [4], [2], [5, 6], [7]], [[1], [3], [0, 4], [2], [5, 6], [7]], [[1], [3], [0], [4], [2, 5, 6], [7]], [[1, 3], [0, 4], [2, 5, 6], [7]], [[1, 3], [0, 4], [2, 5], [6, 7]], [[1, 3], [0, 4], [2], [5, 6, 7]], [[1, 3], [0], [4], [2, 5, 6, 7]], [[1], [3], [0, 4], [2, 5, 6, 7]], [[1, 3], [0, 4], [2, 5, 6, 7]]] := by decide +kernel

def out119 : List Schedule := []

theorem checked119 : fastSearch 7 11 [3, 1, 2, 0, 5, 4, 6, 7] = out119 := by decide +kernel

end MarkedDeterminantCoverage7
