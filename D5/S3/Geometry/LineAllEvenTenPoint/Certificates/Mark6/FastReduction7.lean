/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction7
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction7.checked140
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out140 : List Schedule := []

theorem checked140 : fastSearch 6 10 [4, 1, 0, 5, 3, 2, 6, 7] = out140 := by decide +kernel

def out141 : List Schedule := []

theorem checked141 : fastSearch 6 10 [1, 4, 5, 0, 3, 2, 6, 7] = out141 := by decide +kernel

def out142 : List Schedule := []

theorem checked142 : fastSearch 6 10 [4, 1, 5, 0, 6, 3, 2, 7] = out142 := by decide +kernel

def out143 : List Schedule := []

theorem checked143 : fastSearch 6 10 [4, 1, 5, 0, 3, 2, 7, 6] = out143 := by decide +kernel

def out144 : List Schedule := []

theorem checked144 : fastSearch 6 10 [1, 4, 0, 5, 2, 7, 6, 3] = out144 := by decide +kernel

def out145 : List Schedule := []

theorem checked145 : fastSearch 6 10 [4, 1, 5, 0, 2, 7, 6, 3] = out145 := by decide +kernel

def out146 : List Schedule := []

theorem checked146 : fastSearch 6 10 [4, 1, 0, 5, 7, 6, 3, 2] = out146 := by decide +kernel

def out147 : List Schedule := []

theorem checked147 : fastSearch 6 10 [1, 4, 5, 0, 7, 6, 3, 2] = out147 := by decide +kernel

def out148 : List Schedule := []

theorem checked148 : fastSearch 6 10 [4, 1, 5, 0, 7, 6, 3, 2] = out148 := by decide +kernel

theorem next149 : fastNext 6 [1, 4, 0, 5, 2, 3, 6, 7] = [[[1, 4], [0, 5], [2], [3], [6], [7]], [[1, 4], [0], [5], [2, 3], [6], [7]], [[1], [4], [0, 5], [2, 3], [6], [7]], [[1, 4], [0, 5], [2, 3, 6], [7]], [[1, 4], [0, 5], [2, 3], [6, 7]], [[1], [4], [0], [5], [2], [3, 6, 7]], [[1, 4], [0, 5], [2], [3, 6, 7]], [[1, 4], [0], [5], [2, 3, 6, 7]], [[1], [4], [0, 5], [2, 3, 6, 7]], [[1, 4], [0, 5], [2, 3, 6, 7]]] := by decide +kernel

def out150 : List Schedule := []

theorem checked150 : fastSearch 6 11 [1, 0, 4, 2, 5, 7, 6, 3] = out150 := by decide +kernel

def out151 : List Schedule := []

theorem checked151 : fastSearch 6 11 [1, 4, 0, 5, 2, 7, 6, 3] = out151 := by decide +kernel

theorem next152 : fastNext 6 [1, 0, 4, 2, 5, 3, 6, 7] = [[[1], [0, 4], [2, 5], [3], [6], [7]], [[1], [0], [4], [2], [5], [3, 6, 7]], [[1], [0, 4], [2, 5], [3, 6, 7]]] := by decide +kernel

def out153 : List Schedule := []

theorem checked153 : fastSearch 6 12 [1, 4, 2, 0, 3, 6, 5, 7] = out153 := by decide +kernel

def out154 : List Schedule := []

theorem checked154 : fastSearch 6 12 [1, 4, 2, 0, 6, 5, 3, 7] = out154 := by decide +kernel

def out155 : List Schedule := []

theorem checked155 : fastSearch 6 11 [4, 1, 2, 3, 0, 5, 7, 6] = out155 := by decide +kernel

def out156 : List Schedule := []

theorem checked156 : fastSearch 6 11 [4, 1, 2, 0, 5, 3, 7, 6] = out156 := by decide +kernel

def out157 : List Schedule := []

theorem checked157 : fastSearch 6 11 [4, 1, 2, 0, 3, 7, 5, 6] = out157 := by decide +kernel

def out158 : List Schedule := []

theorem checked158 : fastSearch 6 11 [1, 4, 2, 3, 0, 7, 5, 6] = out158 := by decide +kernel

def out159 : List Schedule := []

theorem checked159 : fastSearch 6 11 [1, 4, 2, 0, 7, 5, 3, 6] = out159 := by decide +kernel

end MarkedDeterminantCoverage6
