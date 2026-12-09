/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction8
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction8.checked160
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out160 : List Schedule := []

theorem checked160 : fastSearch 0 11 [0, 2, 1, 6, 4, 5, 7, 3] = out160 := by decide +kernel

theorem next161 : fastNext 0 [0, 2, 1, 4, 6, 5, 3, 7] = [[[0], [2], [1, 4, 6], [5], [3], [7]], [[0, 2], [1, 4, 6], [5], [3], [7]], [[0], [2], [1, 4], [6], [5], [3, 7]], [[0], [2], [1], [4, 6], [5], [3, 7]]] := by decide +kernel

def out162 : List Schedule := []

theorem checked162 : fastSearch 0 12 [2, 0, 1, 4, 6, 5, 3, 7] = out162 := by decide +kernel

def out163 : List Schedule := []

theorem checked163 : fastSearch 0 11 [0, 4, 2, 3, 1, 5, 7, 6] = out163 := by decide +kernel

def out164 : List Schedule := []

theorem checked164 : fastSearch 0 11 [0, 2, 4, 5, 3, 1, 7, 6] = out164 := by decide +kernel

def out165 : List Schedule := []

theorem checked165 : fastSearch 0 11 [2, 0, 4, 5, 3, 1, 7, 6] = out165 := by decide +kernel

def out166 : List Schedule := []

theorem checked166 : fastSearch 0 11 [4, 2, 0, 5, 3, 1, 7, 6] = out166 := by decide +kernel

def out167 : List Schedule := []

theorem checked167 : fastSearch 0 11 [0, 4, 2, 1, 3, 7, 5, 6] = out167 := by decide +kernel

def out168 : List Schedule := []

theorem checked168 : fastSearch 0 10 [0, 4, 2, 3, 7, 1, 5, 6] = out168 := by decide +kernel

def out169 : List Schedule := []

theorem checked169 : fastSearch 0 10 [0, 4, 2, 3, 1, 7, 6, 5] = out169 := by decide +kernel

def out170 : List Schedule := []

theorem checked170 : fastSearch 0 10 [0, 2, 4, 3, 7, 1, 6, 5] = out170 := by decide +kernel

def out171 : List Schedule := []

theorem checked171 : fastSearch 0 10 [4, 2, 0, 3, 7, 1, 6, 5] = out171 := by decide +kernel

theorem next172 : fastNext 0 [0, 2, 4, 3, 1, 7, 5, 6] = [[[0], [2, 4], [3], [1, 7], [5], [6]], [[0], [2, 4], [3], [1], [7], [5, 6]], [[0], [2], [4], [3], [1, 7], [5, 6]], [[0, 2, 4], [3], [1, 7], [5, 6]]] := by decide +kernel

def out173 : List Schedule := []

theorem checked173 : fastSearch 0 11 [4, 2, 0, 3, 1, 7, 5, 6] = out173 := by decide +kernel

def out174 : List Schedule := []

theorem checked174 : fastSearch 0 10 [0, 4, 2, 7, 1, 5, 3, 6] = out174 := by decide +kernel

def out175 : List Schedule := []

theorem checked175 : fastSearch 0 10 [0, 4, 2, 1, 7, 5, 6, 3] = out175 := by decide +kernel

def out176 : List Schedule := []

theorem checked176 : fastSearch 0 10 [0, 2, 4, 7, 1, 5, 6, 3] = out176 := by decide +kernel

def out177 : List Schedule := []

theorem checked177 : fastSearch 0 10 [4, 2, 0, 7, 1, 5, 6, 3] = out177 := by decide +kernel

theorem next178 : fastNext 0 [0, 2, 4, 1, 7, 5, 3, 6] = [[[0], [2, 4], [1, 7], [5], [3], [6]], [[0], [2, 4], [1], [7], [5], [3, 6]], [[0], [2], [4], [1, 7], [5], [3, 6]], [[0, 2, 4], [1, 7], [5], [3, 6]]] := by decide +kernel

def out179 : List Schedule := []

theorem checked179 : fastSearch 0 11 [2, 0, 4, 1, 7, 5, 3, 6] = out179 := by decide +kernel

end MarkedDeterminantCoverage0
