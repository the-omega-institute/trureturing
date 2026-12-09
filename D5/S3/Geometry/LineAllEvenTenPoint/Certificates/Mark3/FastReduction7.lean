/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction7
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/FastReduction7.checked140
   digest: Kernel-checked exact fast sweep branches for mark 3. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage3

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out140 : List Schedule := []

theorem checked140 : fastSearch 3 10 [4, 6, 3, 1, 0, 7, 5, 2] = out140 := by decide +kernel

theorem next141 : fastNext 3 [4, 0, 1, 3, 6, 2, 5, 7] = [[[4], [0], [1, 3, 6], [2], [5], [7]], [[4], [0, 1], [3], [6], [2, 5], [7]], [[4], [0, 1, 3, 6], [2, 5], [7]], [[4], [0, 1], [3], [6], [2], [5, 7]], [[4], [0, 1, 3, 6], [2], [5, 7]], [[4], [0], [1], [3], [6], [2, 5, 7]], [[4], [0], [1, 3], [6], [2, 5, 7]], [[4], [0, 1, 3], [6], [2, 5, 7]], [[4], [0], [1], [3, 6], [2, 5, 7]], [[4], [0], [1, 3, 6], [2, 5, 7]], [[4], [0, 1, 3, 6], [2, 5, 7]]] := by decide +kernel

def out142 : List Schedule := [[[[4], [0], [1], [3], [2, 6, 7], [5]], [[4], [0], [1, 3, 7], [6], [2], [5]], [[4], [0, 7], [3], [1, 6], [2], [5]], [[4], [7], [0], [3, 6], [1, 2, 5]], [[4, 7], [0, 6], [3], [5], [2], [1]], [[7], [4], [6], [0, 3, 5], [2], [1]], [[7], [4, 6], [5], [3], [0, 2], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

theorem checked142 : fastSearch 3 11 [4, 0, 1, 3, 2, 6, 7, 5] = out142 := by decide +kernel

def out143 : List Schedule := []

theorem checked143 : fastSearch 3 9 [6, 4, 0, 3, 1, 2, 7, 5] = out143 := by decide +kernel

def out144 : List Schedule := [[[[4], [0, 6], [3], [2], [1, 7], [5]], [[4], [6], [0], [3], [2, 7], [1, 5]], [[4], [6], [0, 3, 7], [2], [5], [1]], [[4], [6], [7], [3], [0, 2, 5], [1]], [[4, 6, 7], [3, 5], [2], [0], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]]]

theorem checked144 : fastSearch 3 9 [4, 0, 6, 3, 2, 1, 7, 5] = out144 := by decide +kernel

def out145 : List Schedule := []

theorem checked145 : fastSearch 3 9 [0, 6, 4, 3, 2, 1, 7, 5] = out145 := by decide +kernel

def out146 : List Schedule := []

theorem checked146 : fastSearch 3 9 [4, 0, 6, 3, 1, 7, 2, 5] = out146 := by decide +kernel

def out147 : List Schedule := [[[[0, 6], [4], [3], [1, 7], [2], [5]], [[6], [0], [4], [3, 7], [1, 2, 5]], [[6], [0, 4, 7], [3], [5], [2], [1]], [[6], [7], [4], [0, 3, 5], [2], [1]], [[6, 7], [4], [5], [3], [0, 2], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]], [[[0, 6], [4], [3], [1, 7], [2], [5]], [[6], [0], [4], [3, 7], [1, 2, 5]], [[6], [0, 4, 7], [3], [5], [2], [1]], [[6], [7], [4], [0, 3, 5], [2], [1]], [[6], [7], [4, 5], [3], [0, 2], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]]]

theorem checked147 : fastSearch 3 9 [0, 6, 4, 3, 1, 7, 2, 5] = out147 := by decide +kernel

def out148 : List Schedule := [[[[0, 4, 6], [3, 7], [2], [1], [5]], [[6], [4], [0, 7], [3], [2], [1, 5]], [[6], [4, 7], [0], [3], [2, 5], [1]], [[6], [7], [4], [0, 3, 5], [2], [1]], [[6, 7], [4], [5], [3], [0, 2], [1]], [[7], [6], [4, 5], [3], [2], [0, 1]]], [[[0, 4, 6], [3, 7], [2], [1], [5]], [[6], [4], [0, 7], [3], [2], [1, 5]], [[6], [4, 7], [0], [3], [2, 5], [1]], [[6], [7], [4], [0, 3, 5], [2], [1]], [[6], [7], [4, 5], [3], [0, 2], [1]], [[6, 7], [5], [4], [3], [2], [0, 1]]]]

theorem checked148 : fastSearch 3 9 [0, 4, 6, 3, 7, 2, 1, 5] = out148 := by decide +kernel

def out149 : List Schedule := []

theorem checked149 : fastSearch 3 9 [6, 4, 0, 3, 7, 2, 1, 5] = out149 := by decide +kernel

theorem next150 : fastNext 3 [0, 4, 6, 3, 1, 2, 7, 5] = [[[0, 4, 6], [3], [1], [2], [7], [5]], [[0, 4], [6], [3], [1, 2], [7], [5]], [[0], [4, 6], [3], [1, 2], [7], [5]], [[0, 4], [6], [3], [1], [2, 7], [5]], [[0], [4, 6], [3], [1], [2, 7], [5]], [[0], [4], [6], [3], [1, 2, 7], [5]], [[0, 4, 6], [3], [1, 2, 7], [5]]] := by decide +kernel

def out151 : List Schedule := []

theorem checked151 : fastSearch 3 9 [4, 7, 6, 3, 1, 0, 2, 5] = out151 := by decide +kernel

def out152 : List Schedule := []

theorem checked152 : fastSearch 3 9 [4, 6, 3, 1, 0, 7, 5, 2] = out152 := by decide +kernel

def out153 : List Schedule := []

theorem checked153 : fastSearch 3 9 [4, 0, 1, 3, 7, 6, 5, 2] = out153 := by decide +kernel

def out154 : List Schedule := []

theorem checked154 : fastSearch 3 9 [4, 3, 1, 0, 7, 6, 5, 2] = out154 := by decide +kernel

def out155 : List Schedule := []

theorem checked155 : fastSearch 3 9 [4, 0, 7, 6, 3, 1, 5, 2] = out155 := by decide +kernel

def out156 : List Schedule := []

theorem checked156 : fastSearch 3 9 [4, 7, 6, 3, 1, 0, 5, 2] = out156 := by decide +kernel

theorem next157 : fastNext 3 [4, 0, 1, 3, 6, 7, 2, 5] = [[[4], [0], [1, 3, 6], [7], [2], [5]], [[4], [0, 1], [3], [6, 7], [2], [5]], [[4], [0, 1, 3, 6, 7], [2], [5]], [[4], [0, 1], [3], [6], [7], [2, 5]], [[4], [0, 1, 3, 6], [7], [2, 5]], [[4], [0], [1], [3], [6, 7], [2, 5]], [[4], [0, 1, 3], [6, 7], [2, 5]], [[4], [0, 1], [3, 6, 7], [2, 5]], [[4], [0], [1, 3, 6, 7], [2, 5]], [[4], [0, 1, 3, 6, 7], [2, 5]]] := by decide +kernel

def out158 : List Schedule := []

theorem checked158 : fastSearch 3 10 [4, 0, 6, 3, 1, 7, 2, 5] = out158 := by decide +kernel

theorem next159 : fastNext 3 [0, 4, 1, 3, 6, 2, 7, 5] = [[[0], [4], [1, 3, 6], [2], [7], [5]], [[0, 4], [1], [3], [6], [2, 7], [5]], [[0, 4], [1, 3, 6], [2, 7], [5]]] := by decide +kernel

end MarkedDeterminantCoverage3
