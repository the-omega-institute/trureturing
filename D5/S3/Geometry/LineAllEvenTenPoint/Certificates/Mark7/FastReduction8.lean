/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction8
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction8.checked160
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out160 : List Schedule := []

theorem checked160 : fastSearch 7 11 [1, 3, 5, 2, 0, 7, 6, 4] = out160 := by decide +kernel

def out161 : List Schedule := []

theorem checked161 : fastSearch 7 11 [3, 1, 5, 2, 0, 7, 6, 4] = out161 := by decide +kernel

theorem next162 : fastNext 7 [1, 3, 0, 2, 5, 4, 6, 7] = [[[1, 3], [0, 2], [5], [4], [6], [7]], [[1, 3], [0], [2, 5], [4], [6], [7]], [[1], [3], [0, 2, 5], [4], [6], [7]], [[1, 3], [0], [2], [5], [4, 6], [7]], [[1], [3], [0, 2], [5], [4, 6], [7]], [[1], [3], [0], [2, 5], [4, 6], [7]], [[1, 3], [0, 2, 5], [4, 6], [7]], [[1], [3], [0, 2, 5], [4], [6, 7]], [[1, 3], [0, 2], [5], [4, 6, 7]], [[1, 3], [0], [2, 5], [4, 6, 7]], [[1], [3], [0, 2, 5], [4, 6, 7]], [[1, 3], [0, 2, 5], [4, 6, 7]]] := by decide +kernel

def out163 : List Schedule := []

theorem checked163 : fastSearch 7 11 [1, 5, 3, 0, 4, 2, 6, 7] = out163 := by decide +kernel

def out164 : List Schedule := []

theorem checked164 : fastSearch 7 11 [1, 3, 0, 5, 4, 6, 2, 7] = out164 := by decide +kernel

def out165 : List Schedule := []

theorem checked165 : fastSearch 7 11 [1, 0, 5, 3, 4, 6, 2, 7] = out165 := by decide +kernel

def out166 : List Schedule := []

theorem checked166 : fastSearch 7 11 [1, 5, 3, 0, 4, 2, 7, 6] = out166 := by decide +kernel

def out167 : List Schedule := []

theorem checked167 : fastSearch 7 11 [1, 5, 3, 0, 4, 7, 6, 2] = out167 := by decide +kernel

theorem next168 : fastNext 7 [1, 0, 3, 5, 4, 2, 6, 7] = [[[1], [0, 3, 5], [4], [2], [6], [7]], [[1], [0, 3], [5], [4], [2, 6], [7]], [[1], [0], [3, 5], [4], [2, 6], [7]], [[1], [0, 3, 5], [4], [2], [6, 7]], [[1], [0, 3, 5], [4], [2, 6, 7]]] := by decide +kernel

def out169 : List Schedule := []

theorem checked169 : fastSearch 7 11 [3, 1, 2, 0, 4, 6, 5, 7] = out169 := by decide +kernel

def out170 : List Schedule := []

theorem checked170 : fastSearch 7 11 [1, 3, 4, 2, 0, 6, 5, 7] = out170 := by decide +kernel

def out171 : List Schedule := []

theorem checked171 : fastSearch 7 11 [3, 1, 0, 2, 6, 4, 5, 7] = out171 := by decide +kernel

def out172 : List Schedule := []

theorem checked172 : fastSearch 7 10 [3, 1, 2, 6, 0, 4, 5, 7] = out172 := by decide +kernel

def out173 : List Schedule := []

theorem checked173 : fastSearch 7 10 [3, 1, 2, 0, 6, 5, 4, 7] = out173 := by decide +kernel

def out174 : List Schedule := []

theorem checked174 : fastSearch 7 10 [1, 3, 2, 6, 0, 5, 4, 7] = out174 := by decide +kernel

def out175 : List Schedule := []

theorem checked175 : fastSearch 7 10 [3, 1, 2, 6, 0, 7, 5, 4] = out175 := by decide +kernel

theorem next176 : fastNext 7 [1, 3, 2, 0, 6, 4, 5, 7] = [[[1, 3], [2], [0, 6], [4], [5], [7]], [[1, 3], [2], [0], [6], [4, 5], [7]], [[1], [3], [2], [0, 6], [4, 5], [7]], [[1, 3], [2], [0, 6], [4, 5, 7]]] := by decide +kernel

def out177 : List Schedule := []

theorem checked177 : fastSearch 7 10 [3, 1, 6, 0, 4, 2, 5, 7] = out177 := by decide +kernel

def out178 : List Schedule := []

theorem checked178 : fastSearch 7 10 [3, 1, 0, 6, 4, 5, 2, 7] = out178 := by decide +kernel

def out179 : List Schedule := []

theorem checked179 : fastSearch 7 10 [1, 3, 6, 0, 4, 5, 2, 7] = out179 := by decide +kernel

end MarkedDeterminantCoverage7
