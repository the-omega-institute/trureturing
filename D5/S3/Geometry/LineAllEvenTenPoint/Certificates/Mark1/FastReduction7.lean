/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction7
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction7.checked140
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out140 : List Schedule := []

theorem checked140 : fastSearch 1 11 [0, 1, 5, 2, 6, 4, 7, 3] = out140 := by decide +kernel

def out141 : List Schedule := []

theorem checked141 : fastSearch 1 11 [5, 1, 0, 2, 6, 4, 7, 3] = out141 := by decide +kernel

def out142 : List Schedule := []

theorem checked142 : fastSearch 1 11 [5, 1, 0, 6, 4, 2, 7, 3] = out142 := by decide +kernel

theorem next143 : fastNext 1 [0, 1, 5, 2, 4, 6, 3, 7] = [[[0, 1, 5], [2], [4], [6], [3], [7]], [[0], [1], [5], [2, 4, 6], [3], [7]], [[0, 1], [5], [2, 4, 6], [3], [7]], [[0], [1, 5], [2, 4, 6], [3], [7]], [[0, 1, 5], [2, 4, 6], [3], [7]], [[0], [1], [5], [2, 4], [6], [3, 7]], [[0, 1, 5], [2, 4], [6], [3, 7]], [[0], [1], [5], [2], [4, 6], [3, 7]], [[0, 1, 5], [2], [4, 6], [3, 7]], [[0, 1, 5], [2, 4, 6], [3, 7]]] := by decide +kernel

def out144 : List Schedule := []

theorem checked144 : fastSearch 1 12 [5, 2, 1, 0, 4, 6, 3, 7] = out144 := by decide +kernel

def out145 : List Schedule := []

theorem checked145 : fastSearch 1 11 [5, 1, 0, 2, 4, 3, 7, 6] = out145 := by decide +kernel

def out146 : List Schedule := []

theorem checked146 : fastSearch 1 11 [0, 1, 5, 4, 2, 7, 3, 6] = out146 := by decide +kernel

def out147 : List Schedule := []

theorem checked147 : fastSearch 1 11 [5, 1, 0, 4, 2, 7, 3, 6] = out147 := by decide +kernel

theorem next148 : fastNext 1 [0, 1, 5, 2, 4, 3, 7, 6] = [[[0, 1, 5], [2], [4], [3], [7], [6]], [[0], [1], [5], [2, 4], [3, 7], [6]], [[0, 1, 5], [2, 4], [3, 7], [6]]] := by decide +kernel

def out149 : List Schedule := []

theorem checked149 : fastSearch 1 12 [5, 2, 1, 0, 4, 3, 7, 6] = out149 := by decide +kernel

def out150 : List Schedule := []

theorem checked150 : fastSearch 1 12 [0, 1, 2, 5, 4, 7, 6, 3] = out150 := by decide +kernel

def out151 : List Schedule := []

theorem checked151 : fastSearch 1 12 [1, 0, 2, 5, 4, 7, 6, 3] = out151 := by decide +kernel

def out152 : List Schedule := []

theorem checked152 : fastSearch 1 12 [0, 2, 1, 5, 4, 7, 6, 3] = out152 := by decide +kernel

def out153 : List Schedule := []

theorem checked153 : fastSearch 1 12 [2, 1, 0, 5, 4, 7, 6, 3] = out153 := by decide +kernel

def out154 : List Schedule := []

theorem checked154 : fastSearch 1 12 [0, 5, 2, 1, 4, 7, 6, 3] = out154 := by decide +kernel

def out155 : List Schedule := []

theorem checked155 : fastSearch 1 12 [5, 2, 1, 0, 4, 7, 6, 3] = out155 := by decide +kernel

theorem next156 : fastNext 1 [0, 1, 2, 5, 4, 3, 6, 7] = [[[0, 1, 2], [5], [4], [3], [6], [7]], [[0], [1], [2, 5], [4], [3, 6], [7]], [[0, 1, 2, 5], [4], [3, 6], [7]], [[0], [1], [2, 5], [4], [3], [6, 7]], [[0, 1, 2, 5], [4], [3], [6, 7]], [[0], [1], [2], [5], [4], [3, 6, 7]], [[0, 1], [2], [5], [4], [3, 6, 7]], [[0], [1, 2], [5], [4], [3, 6, 7]], [[0, 1, 2], [5], [4], [3, 6, 7]], [[0], [1, 2, 5], [4], [3, 6, 7]], [[0, 1, 2, 5], [4], [3, 6, 7]]] := by decide +kernel

def out157 : List Schedule := []

theorem checked157 : fastSearch 1 12 [1, 5, 2, 0, 4, 3, 6, 7] = out157 := by decide +kernel

def out158 : List Schedule := []

theorem checked158 : fastSearch 1 10 [1, 5, 2, 6, 0, 4, 3, 7] = out158 := by decide +kernel

def out159 : List Schedule := []

theorem checked159 : fastSearch 1 10 [1, 5, 2, 0, 6, 4, 7, 3] = out159 := by decide +kernel

end MarkedDeterminantCoverage1
