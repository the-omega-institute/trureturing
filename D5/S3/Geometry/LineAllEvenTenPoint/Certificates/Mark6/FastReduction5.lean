/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction5
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction5.checked100
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out100 : List Schedule := []

theorem checked100 : fastSearch 6 11 [3, 0, 5, 2, 4, 1, 7, 6] = out100 := by decide +kernel

def out101 : List Schedule := []

theorem checked101 : fastSearch 6 11 [3, 0, 2, 5, 4, 7, 1, 6] = out101 := by decide +kernel

def out102 : List Schedule := []

theorem checked102 : fastSearch 6 11 [0, 3, 5, 2, 4, 7, 1, 6] = out102 := by decide +kernel

theorem next103 : fastNext 6 [0, 3, 2, 5, 4, 1, 7, 6] = [[[0, 3], [2, 5], [4], [1], [7], [6]], [[0, 3], [2], [5], [4], [1, 7], [6]], [[0], [3], [2, 5], [4], [1, 7], [6]]] := by decide +kernel

def out104 : List Schedule := []

theorem checked104 : fastSearch 6 12 [0, 3, 2, 1, 4, 7, 6, 5] = out104 := by decide +kernel

def out105 : List Schedule := []

theorem checked105 : fastSearch 6 12 [3, 0, 2, 4, 1, 7, 6, 5] = out105 := by decide +kernel

def out106 : List Schedule := []

theorem checked106 : fastSearch 6 12 [3, 0, 2, 1, 7, 6, 5, 4] = out106 := by decide +kernel

def out107 : List Schedule := []

theorem checked107 : fastSearch 6 12 [0, 3, 2, 7, 6, 5, 4, 1] = out107 := by decide +kernel

def out108 : List Schedule := []

theorem checked108 : fastSearch 6 12 [3, 0, 2, 7, 6, 5, 4, 1] = out108 := by decide +kernel

theorem next109 : fastNext 6 [0, 3, 2, 1, 4, 5, 6, 7] = [[[0, 3], [2], [1, 4], [5], [6], [7]], [[0, 3], [2], [1], [4, 5], [6], [7]], [[0], [3], [2], [1, 4, 5], [6], [7]], [[0, 3], [2], [1, 4, 5, 6], [7]], [[0], [3], [2], [1, 4, 5], [6, 7]], [[0], [3], [2], [1], [4], [5, 6, 7]], [[0, 3], [2], [1, 4], [5, 6, 7]], [[0, 3], [2], [1], [4, 5, 6, 7]], [[0], [3], [2], [1, 4, 5, 6, 7]], [[0, 3], [2], [1, 4, 5, 6, 7]]] := by decide +kernel

def out110 : List Schedule := []

theorem checked110 : fastSearch 6 11 [4, 1, 2, 3, 0, 5, 6, 7] = out110 := by decide +kernel

def out111 : List Schedule := []

theorem checked111 : fastSearch 6 11 [4, 1, 2, 0, 5, 3, 6, 7] = out111 := by decide +kernel

def out112 : List Schedule := []

theorem checked112 : fastSearch 6 11 [1, 4, 2, 5, 3, 0, 6, 7] = out112 := by decide +kernel

def out113 : List Schedule := []

theorem checked113 : fastSearch 6 11 [4, 1, 2, 6, 5, 3, 0, 7] = out113 := by decide +kernel

def out114 : List Schedule := []

theorem checked114 : fastSearch 6 11 [1, 4, 2, 5, 3, 0, 7, 6] = out114 := by decide +kernel

def out115 : List Schedule := []

theorem checked115 : fastSearch 6 11 [1, 4, 2, 0, 3, 7, 6, 5] = out115 := by decide +kernel

def out116 : List Schedule := []

theorem checked116 : fastSearch 6 11 [4, 1, 2, 3, 0, 7, 6, 5] = out116 := by decide +kernel

def out117 : List Schedule := []

theorem checked117 : fastSearch 6 11 [4, 1, 2, 0, 7, 6, 5, 3] = out117 := by decide +kernel

def out118 : List Schedule := []

theorem checked118 : fastSearch 6 11 [1, 4, 2, 7, 6, 5, 3, 0] = out118 := by decide +kernel

def out119 : List Schedule := []

theorem checked119 : fastSearch 6 11 [4, 1, 2, 7, 6, 5, 3, 0] = out119 := by decide +kernel

end MarkedDeterminantCoverage6
