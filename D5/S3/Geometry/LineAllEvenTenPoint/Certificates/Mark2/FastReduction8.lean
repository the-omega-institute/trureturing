/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction8
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction8.checked160
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out160 : List Schedule := []

theorem checked160 : fastSearch 2 11 [0, 2, 5, 1, 6, 4, 7, 3] = out160 := by decide +kernel

def out161 : List Schedule := []

theorem checked161 : fastSearch 2 11 [5, 2, 0, 1, 6, 4, 7, 3] = out161 := by decide +kernel

def out162 : List Schedule := []

theorem checked162 : fastSearch 2 11 [5, 2, 0, 6, 4, 1, 7, 3] = out162 := by decide +kernel

theorem next163 : fastNext 2 [0, 2, 5, 1, 4, 6, 3, 7] = [[[0, 2, 5], [1], [4], [6], [3], [7]], [[0], [2], [5], [1, 4, 6], [3], [7]], [[0, 2], [5], [1, 4, 6], [3], [7]], [[0], [2, 5], [1, 4, 6], [3], [7]], [[0, 2, 5], [1, 4, 6], [3], [7]], [[0], [2], [5], [1, 4], [6], [3, 7]], [[0, 2, 5], [1, 4], [6], [3, 7]], [[0], [2], [5], [1], [4, 6], [3, 7]], [[0, 2, 5], [1], [4, 6], [3, 7]], [[0, 2, 5], [1, 4, 6], [3, 7]]] := by decide +kernel

def out164 : List Schedule := []

theorem checked164 : fastSearch 2 12 [0, 2, 5, 1, 4, 3, 7, 6] = out164 := by decide +kernel

def out165 : List Schedule := []

theorem checked165 : fastSearch 2 12 [2, 0, 1, 5, 4, 7, 6, 3] = out165 := by decide +kernel

theorem next166 : fastNext 2 [0, 2, 1, 5, 4, 3, 6, 7] = [[[0], [2], [1, 5], [4], [3, 6], [7]], [[0], [2], [1, 5], [4], [3], [6, 7]], [[0], [2], [1], [5], [4], [3, 6, 7]], [[0, 2], [1], [5], [4], [3, 6, 7]]] := by decide +kernel

def out167 : List Schedule := []

theorem checked167 : fastSearch 2 11 [2, 5, 1, 4, 0, 6, 3, 7] = out167 := by decide +kernel

def out168 : List Schedule := []

theorem checked168 : fastSearch 2 11 [2, 5, 1, 0, 6, 4, 3, 7] = out168 := by decide +kernel

def out169 : List Schedule := []

theorem checked169 : fastSearch 2 11 [2, 1, 5, 6, 4, 0, 3, 7] = out169 := by decide +kernel

def out170 : List Schedule := []

theorem checked170 : fastSearch 2 11 [2, 5, 1, 0, 4, 6, 7, 3] = out170 := by decide +kernel

def out171 : List Schedule := []

theorem checked171 : fastSearch 2 11 [2, 1, 5, 4, 0, 6, 7, 3] = out171 := by decide +kernel

def out172 : List Schedule := []

theorem checked172 : fastSearch 2 11 [2, 1, 5, 0, 6, 4, 7, 3] = out172 := by decide +kernel

def out173 : List Schedule := []

theorem checked173 : fastSearch 2 11 [2, 5, 1, 6, 4, 0, 7, 3] = out173 := by decide +kernel

theorem next174 : fastNext 2 [2, 1, 5, 0, 4, 6, 3, 7] = [[[2], [1, 5], [0, 4], [6], [3], [7]], [[2], [1, 5], [0], [4, 6], [3], [7]], [[2], [1], [5], [0, 4, 6], [3], [7]], [[2], [1, 5], [0], [4], [6], [3, 7]], [[2], [1], [5], [0, 4], [6], [3, 7]], [[2], [1], [5], [0], [4, 6], [3, 7]], [[2], [1, 5], [0, 4, 6], [3, 7]]] := by decide +kernel

def out175 : List Schedule := []

theorem checked175 : fastSearch 2 11 [2, 5, 1, 4, 0, 3, 7, 6] = out175 := by decide +kernel

def out176 : List Schedule := []

theorem checked176 : fastSearch 2 11 [2, 5, 1, 0, 4, 7, 3, 6] = out176 := by decide +kernel

def out177 : List Schedule := []

theorem checked177 : fastSearch 2 11 [2, 1, 5, 4, 0, 7, 3, 6] = out177 := by decide +kernel

theorem next178 : fastNext 2 [2, 1, 5, 0, 4, 3, 7, 6] = [[[2], [1, 5], [0, 4], [3], [7], [6]], [[2], [1, 5], [0], [4], [3, 7], [6]], [[2], [1], [5], [0, 4], [3, 7], [6]]] := by decide +kernel

theorem next179 : fastNext 2 [2, 1, 0, 5, 4, 3, 6, 7] = [[[2], [1], [0, 5], [4], [3, 6], [7]], [[2], [1], [0, 5], [4], [3], [6, 7]], [[2], [1], [0], [5], [4], [3, 6, 7]]] := by decide +kernel

end MarkedDeterminantCoverage2
