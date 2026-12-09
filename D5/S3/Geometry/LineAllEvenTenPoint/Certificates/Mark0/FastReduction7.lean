/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction7
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction7.checked140
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out140 : List Schedule := []

theorem checked140 : fastSearch 0 9 [0, 2, 6, 4, 7, 1, 3, 5] = out140 := by decide +kernel

def out141 : List Schedule := []

theorem checked141 : fastSearch 0 9 [6, 4, 2, 0, 7, 1, 3, 5] = out141 := by decide +kernel

def out142 : List Schedule := []

theorem checked142 : fastSearch 0 9 [0, 4, 2, 6, 1, 7, 5, 3] = out142 := by decide +kernel

def out143 : List Schedule := []

theorem checked143 : fastSearch 0 9 [0, 2, 6, 4, 1, 7, 5, 3] = out143 := by decide +kernel

def out144 : List Schedule := []

theorem checked144 : fastSearch 0 9 [6, 4, 2, 0, 1, 7, 5, 3] = out144 := by decide +kernel

def out145 : List Schedule := []

theorem checked145 : fastSearch 0 9 [0, 2, 4, 6, 7, 1, 5, 3] = out145 := by decide +kernel

def out146 : List Schedule := []

theorem checked146 : fastSearch 0 9 [4, 2, 0, 6, 7, 1, 5, 3] = out146 := by decide +kernel

def out147 : List Schedule := []

theorem checked147 : fastSearch 0 9 [2, 0, 6, 4, 7, 1, 5, 3] = out147 := by decide +kernel

def out148 : List Schedule := []

theorem checked148 : fastSearch 0 9 [0, 6, 4, 2, 7, 1, 5, 3] = out148 := by decide +kernel

def out149 : List Schedule := []

theorem checked149 : fastSearch 0 9 [6, 4, 2, 0, 7, 1, 5, 3] = out149 := by decide +kernel

theorem next150 : fastNext 0 [0, 2, 4, 6, 1, 7, 3, 5] = [[[0], [2, 4, 6], [1], [7], [3], [5]], [[0], [2, 4], [6], [1, 7], [3], [5]], [[0], [2], [4, 6], [1, 7], [3], [5]], [[0, 2, 4, 6], [1, 7], [3], [5]], [[0], [2, 4], [6], [1], [7], [3, 5]], [[0], [2], [4, 6], [1], [7], [3, 5]], [[0, 2, 4, 6], [1], [7], [3, 5]], [[0], [2], [4], [6], [1, 7], [3, 5]], [[0, 2, 4], [6], [1, 7], [3, 5]], [[0, 2], [4, 6], [1, 7], [3, 5]], [[0], [2, 4, 6], [1, 7], [3, 5]], [[0, 2, 4, 6], [1, 7], [3, 5]]] := by decide +kernel

def out151 : List Schedule := []

theorem checked151 : fastSearch 0 10 [4, 2, 0, 6, 1, 7, 3, 5] = out151 := by decide +kernel

theorem next152 : fastNext 0 [0, 2, 4, 1, 6, 3, 7, 5] = [[[0], [2, 4], [1, 6], [3], [7], [5]], [[0], [2, 4], [1], [6], [3, 7], [5]], [[0], [2], [4], [1, 6], [3, 7], [5]], [[0, 2, 4], [1, 6], [3, 7], [5]]] := by decide +kernel

def out153 : List Schedule := []

theorem checked153 : fastSearch 0 11 [4, 2, 0, 1, 6, 3, 7, 5] = out153 := by decide +kernel

def out154 : List Schedule := []

theorem checked154 : fastSearch 0 11 [0, 4, 2, 6, 3, 1, 7, 5] = out154 := by decide +kernel

def out155 : List Schedule := []

theorem checked155 : fastSearch 0 11 [4, 2, 0, 6, 3, 1, 7, 5] = out155 := by decide +kernel

theorem next156 : fastNext 0 [0, 2, 4, 1, 3, 6, 5, 7] = [[[0], [2, 4], [1, 3], [6], [5], [7]], [[0], [2, 4], [1], [3, 6], [5], [7]], [[0], [2], [4], [1, 3, 6], [5], [7]], [[0, 2], [4], [1, 3, 6], [5], [7]], [[0, 2, 4], [1, 3, 6], [5], [7]], [[0], [2, 4], [1], [3], [6], [5, 7]], [[0], [2], [4], [1, 3], [6], [5, 7]], [[0, 2, 4], [1, 3], [6], [5, 7]], [[0], [2], [4], [1], [3, 6], [5, 7]], [[0, 2, 4], [1], [3, 6], [5, 7]], [[0], [2, 4], [1, 3, 6], [5, 7]], [[0, 2, 4], [1, 3, 6], [5, 7]]] := by decide +kernel

def out157 : List Schedule := []

theorem checked157 : fastSearch 0 11 [0, 2, 6, 4, 1, 5, 3, 7] = out157 := by decide +kernel

def out158 : List Schedule := []

theorem checked158 : fastSearch 0 11 [2, 0, 6, 4, 1, 5, 3, 7] = out158 := by decide +kernel

def out159 : List Schedule := []

theorem checked159 : fastSearch 0 11 [0, 2, 4, 1, 6, 5, 7, 3] = out159 := by decide +kernel

end MarkedDeterminantCoverage0
