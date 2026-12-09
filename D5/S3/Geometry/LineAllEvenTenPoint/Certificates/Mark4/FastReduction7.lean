/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction7
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark4/FastReduction7.checked140
   digest: Kernel-checked exact fast sweep branches for mark 4. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage4

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out140 : List Schedule := []

theorem checked140 : fastSearch 4 11 [1, 3, 7, 5, 4, 2, 0, 6] = out140 := by decide +kernel

def out141 : List Schedule := []

theorem checked141 : fastSearch 4 11 [3, 1, 7, 5, 4, 2, 0, 6] = out141 := by decide +kernel

theorem next142 : fastNext 4 [1, 3, 0, 2, 4, 5, 7, 6] = [[[1, 3], [0, 2], [4], [5], [7], [6]], [[1], [3], [0], [2, 4, 5], [7], [6]], [[1, 3], [0, 2, 4, 5], [7], [6]], [[1, 3], [0], [2], [4], [5, 7], [6]], [[1], [3], [0, 2], [4], [5, 7], [6]], [[1, 3], [0, 2, 4], [5, 7], [6]], [[1, 3], [0, 2], [4, 5, 7], [6]], [[1, 3], [0], [2, 4, 5, 7], [6]], [[1], [3], [0, 2, 4, 5, 7], [6]], [[1, 3], [0, 2, 4, 5, 7], [6]]] := by decide +kernel

def out143 : List Schedule := []

theorem checked143 : fastSearch 4 11 [3, 1, 5, 0, 4, 2, 7, 6] = out143 := by decide +kernel

def out144 : List Schedule := []

theorem checked144 : fastSearch 4 11 [3, 1, 0, 5, 4, 7, 2, 6] = out144 := by decide +kernel

def out145 : List Schedule := []

theorem checked145 : fastSearch 4 10 [5, 3, 1, 0, 4, 7, 2, 6] = out145 := by decide +kernel

def out146 : List Schedule := []

theorem checked146 : fastSearch 4 10 [5, 3, 1, 4, 0, 7, 2, 6] = out146 := by decide +kernel

def out147 : List Schedule := []

theorem checked147 : fastSearch 4 10 [5, 3, 1, 0, 7, 4, 2, 6] = out147 := by decide +kernel

def out148 : List Schedule := []

theorem checked148 : fastSearch 4 9 [3, 1, 7, 5, 4, 0, 2, 6] = out148 := by decide +kernel

def out149 : List Schedule := [[[[1, 7], [5], [3], [4], [0], [2, 6]], [[7], [1, 5], [3], [4], [0, 6], [2]], [[7], [5], [1, 3, 4, 6], [0, 2]], [[7], [5, 6], [4], [3], [1, 2], [0]]]]

theorem checked149 : fastSearch 4 9 [1, 7, 5, 3, 4, 0, 2, 6] = out149 := by decide +kernel

def out150 : List Schedule := []

theorem checked150 : fastSearch 4 9 [3, 1, 5, 7, 4, 2, 0, 6] = out150 := by decide +kernel

def out151 : List Schedule := []

theorem checked151 : fastSearch 4 9 [1, 5, 3, 7, 4, 2, 0, 6] = out151 := by decide +kernel

def out152 : List Schedule := []

theorem checked152 : fastSearch 4 9 [1, 3, 7, 5, 4, 2, 0, 6] = out152 := by decide +kernel

def out153 : List Schedule := []

theorem checked153 : fastSearch 4 9 [1, 3, 7, 5, 4, 0, 6, 2] = out153 := by decide +kernel

def out154 : List Schedule := []

theorem checked154 : fastSearch 4 9 [1, 3, 5, 7, 4, 6, 2, 0] = out154 := by decide +kernel

def out155 : List Schedule := []

theorem checked155 : fastSearch 4 9 [5, 3, 1, 7, 4, 6, 2, 0] = out155 := by decide +kernel

def out156 : List Schedule := []

theorem checked156 : fastSearch 4 9 [3, 1, 7, 5, 4, 6, 2, 0] = out156 := by decide +kernel

def out157 : List Schedule := []

theorem checked157 : fastSearch 4 9 [1, 7, 5, 3, 4, 6, 2, 0] = out157 := by decide +kernel

def out158 : List Schedule := []

theorem checked158 : fastSearch 4 9 [7, 5, 3, 1, 4, 6, 2, 0] = out158 := by decide +kernel

theorem next159 : fastNext 4 [1, 3, 5, 7, 4, 0, 2, 6] = [[[1, 3, 5], [7], [4], [0], [2], [6]], [[1, 3], [5, 7], [4], [0], [2], [6]], [[1], [3, 5, 7], [4], [0], [2], [6]], [[1, 3], [5], [7], [4], [0, 2], [6]], [[1], [3, 5], [7], [4], [0, 2], [6]], [[1], [3], [5, 7], [4], [0, 2], [6]], [[1, 3], [5], [7], [4], [0], [2, 6]], [[1], [3, 5], [7], [4], [0], [2, 6]], [[1], [3], [5, 7], [4], [0], [2, 6]], [[1], [3], [5], [7], [4], [0, 2, 6]], [[1, 3, 5], [7], [4], [0, 2, 6]], [[1, 3], [5, 7], [4], [0, 2, 6]], [[1], [3, 5, 7], [4], [0, 2, 6]], [[1, 3, 5, 7], [4], [0, 2, 6]]] := by decide +kernel

end MarkedDeterminantCoverage4
