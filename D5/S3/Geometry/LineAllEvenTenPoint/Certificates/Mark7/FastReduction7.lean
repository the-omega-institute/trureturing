/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction7
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction7.checked140
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out140 : List Schedule := []

theorem checked140 : fastSearch 7 10 [3, 1, 0, 5, 6, 2, 4, 7] = out140 := by decide +kernel

def out141 : List Schedule := []

theorem checked141 : fastSearch 7 9 [5, 3, 1, 0, 6, 2, 4, 7] = out141 := by decide +kernel

def out142 : List Schedule := []

theorem checked142 : fastSearch 7 9 [3, 1, 5, 6, 0, 2, 4, 7] = out142 := by decide +kernel

def out143 : List Schedule := []

theorem checked143 : fastSearch 7 9 [1, 5, 3, 6, 0, 2, 4, 7] = out143 := by decide +kernel

def out144 : List Schedule := []

theorem checked144 : fastSearch 7 9 [3, 1, 5, 0, 6, 4, 2, 7] = out144 := by decide +kernel

def out145 : List Schedule := []

theorem checked145 : fastSearch 7 9 [1, 5, 3, 0, 6, 4, 2, 7] = out145 := by decide +kernel

def out146 : List Schedule := []

theorem checked146 : fastSearch 7 9 [1, 3, 5, 6, 0, 4, 2, 7] = out146 := by decide +kernel

def out147 : List Schedule := []

theorem checked147 : fastSearch 7 9 [5, 3, 1, 6, 0, 4, 2, 7] = out147 := by decide +kernel

def out148 : List Schedule := []

theorem checked148 : fastSearch 7 9 [5, 3, 1, 0, 6, 2, 7, 4] = out148 := by decide +kernel

def out149 : List Schedule := []

theorem checked149 : fastSearch 7 9 [5, 3, 1, 0, 6, 7, 4, 2] = out149 := by decide +kernel

def out150 : List Schedule := []

theorem checked150 : fastSearch 7 9 [3, 1, 5, 6, 0, 7, 4, 2] = out150 := by decide +kernel

def out151 : List Schedule := []

theorem checked151 : fastSearch 7 9 [1, 5, 3, 6, 0, 7, 4, 2] = out151 := by decide +kernel

def out152 : List Schedule := []

theorem checked152 : fastSearch 7 9 [5, 3, 1, 6, 0, 7, 4, 2] = out152 := by decide +kernel

theorem next153 : fastNext 7 [1, 3, 5, 0, 6, 2, 4, 7] = [[[1, 3, 5], [0], [6], [2], [4], [7]], [[1, 3], [5], [0, 6], [2], [4], [7]], [[1], [3, 5], [0, 6], [2], [4], [7]], [[1, 3], [5], [0], [6], [2, 4], [7]], [[1], [3, 5], [0], [6], [2, 4], [7]], [[1], [3], [5], [0, 6], [2, 4], [7]], [[1, 3, 5], [0, 6], [2, 4], [7]], [[1, 3, 5], [0], [6], [2], [4, 7]], [[1, 3, 5], [0], [6], [2, 4, 7]], [[1, 3], [5], [0, 6], [2, 4, 7]], [[1], [3, 5], [0, 6], [2, 4, 7]], [[1, 3, 5], [0, 6], [2, 4, 7]]] := by decide +kernel

def out154 : List Schedule := []

theorem checked154 : fastSearch 7 10 [3, 1, 5, 0, 6, 2, 7, 4] = out154 := by decide +kernel

theorem next155 : fastNext 7 [1, 3, 0, 5, 2, 6, 4, 7] = [[[1, 3], [0, 5], [2], [6], [4], [7]], [[1, 3], [0], [5], [2, 6], [4], [7]], [[1], [3], [0, 5], [2, 6], [4], [7]], [[1, 3], [0, 5], [2, 6], [4, 7]]] := by decide +kernel

def out156 : List Schedule := []

theorem checked156 : fastSearch 7 11 [3, 1, 5, 2, 0, 6, 4, 7] = out156 := by decide +kernel

def out157 : List Schedule := []

theorem checked157 : fastSearch 7 11 [1, 3, 5, 2, 0, 4, 7, 6] = out157 := by decide +kernel

def out158 : List Schedule := []

theorem checked158 : fastSearch 7 11 [3, 1, 2, 0, 5, 7, 6, 4] = out158 := by decide +kernel

def out159 : List Schedule := []

theorem checked159 : fastSearch 7 11 [3, 1, 0, 5, 2, 7, 6, 4] = out159 := by decide +kernel

end MarkedDeterminantCoverage7
