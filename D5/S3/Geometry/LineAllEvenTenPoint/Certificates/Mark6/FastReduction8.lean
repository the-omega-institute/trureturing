/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction8
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction8.next160
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next160 : fastNext 6 [1, 4, 2, 0, 3, 5, 7, 6] = [[[1, 4], [2], [0, 3], [5], [7], [6]], [[1, 4], [2], [0], [3, 5], [7], [6]], [[1], [4], [2], [0, 3, 5], [7], [6]], [[1, 4], [2], [0], [3], [5, 7], [6]], [[1], [4], [2], [0, 3], [5, 7], [6]], [[1], [4], [2], [0], [3, 5, 7], [6]]] := by decide +kernel

def out161 : List Schedule := []

theorem checked161 : fastSearch 6 12 [1, 0, 2, 4, 3, 7, 6, 5] = out161 := by decide +kernel

def out162 : List Schedule := []

theorem checked162 : fastSearch 6 12 [1, 4, 2, 0, 3, 7, 6, 5] = out162 := by decide +kernel

def out163 : List Schedule := []

theorem checked163 : fastSearch 6 12 [1, 2, 0, 4, 7, 6, 5, 3] = out163 := by decide +kernel

def out164 : List Schedule := []

theorem checked164 : fastSearch 6 12 [1, 0, 4, 2, 7, 6, 5, 3] = out164 := by decide +kernel

def out165 : List Schedule := []

theorem checked165 : fastSearch 6 12 [1, 4, 2, 0, 7, 6, 5, 3] = out165 := by decide +kernel

theorem next166 : fastNext 6 [1, 0, 2, 4, 3, 5, 6, 7] = [[[1], [0, 2, 4], [3], [5], [6], [7]], [[1], [0, 2], [4], [3, 5], [6], [7]], [[1], [0], [2, 4], [3, 5], [6], [7]], [[1], [0, 2, 4], [3], [5, 6], [7]], [[1], [0, 2, 4], [3, 5, 6], [7]], [[1], [0, 2, 4], [3], [5], [6, 7]], [[1], [0], [2], [4], [3], [5, 6, 7]], [[1], [0, 2, 4], [3], [5, 6, 7]], [[1], [0, 2], [4], [3, 5, 6, 7]], [[1], [0], [2, 4], [3, 5, 6, 7]], [[1], [0, 2, 4], [3, 5, 6, 7]]] := by decide +kernel

def out167 : List Schedule := []

theorem checked167 : fastSearch 6 10 [4, 2, 3, 0, 1, 5, 6, 7] = out167 := by decide +kernel

def out168 : List Schedule := []

theorem checked168 : fastSearch 6 10 [4, 2, 0, 3, 5, 1, 6, 7] = out168 := by decide +kernel

def out169 : List Schedule := []

theorem checked169 : fastSearch 6 10 [2, 4, 3, 0, 5, 1, 6, 7] = out169 := by decide +kernel

def out170 : List Schedule := []

theorem checked170 : fastSearch 6 10 [4, 2, 3, 0, 6, 5, 1, 7] = out170 := by decide +kernel

def out171 : List Schedule := []

theorem checked171 : fastSearch 6 10 [4, 2, 3, 0, 5, 1, 7, 6] = out171 := by decide +kernel

def out172 : List Schedule := []

theorem checked172 : fastSearch 6 10 [2, 4, 0, 3, 1, 7, 6, 5] = out172 := by decide +kernel

def out173 : List Schedule := []

theorem checked173 : fastSearch 6 10 [4, 2, 3, 0, 1, 7, 6, 5] = out173 := by decide +kernel

def out174 : List Schedule := []

theorem checked174 : fastSearch 6 10 [4, 2, 0, 3, 7, 6, 5, 1] = out174 := by decide +kernel

def out175 : List Schedule := []

theorem checked175 : fastSearch 6 10 [2, 4, 3, 0, 7, 6, 5, 1] = out175 := by decide +kernel

def out176 : List Schedule := []

theorem checked176 : fastSearch 6 10 [4, 2, 3, 0, 7, 6, 5, 1] = out176 := by decide +kernel

theorem next177 : fastNext 6 [2, 4, 0, 3, 1, 5, 6, 7] = [[[2, 4], [0, 3], [1], [5], [6], [7]], [[2, 4], [0], [3], [1, 5], [6], [7]], [[2], [4], [0, 3], [1, 5], [6], [7]], [[2, 4], [0, 3], [1, 5, 6], [7]], [[2, 4], [0, 3], [1, 5], [6, 7]], [[2], [4], [0], [3], [1], [5, 6, 7]], [[2, 4], [0, 3], [1], [5, 6, 7]], [[2, 4], [0], [3], [1, 5, 6, 7]], [[2], [4], [0, 3], [1, 5, 6, 7]], [[2, 4], [0, 3], [1, 5, 6, 7]]] := by decide +kernel

def out178 : List Schedule := []

theorem checked178 : fastSearch 6 10 [4, 2, 1, 0, 5, 3, 6, 7] = out178 := by decide +kernel

def out179 : List Schedule := []

theorem checked179 : fastSearch 6 10 [4, 2, 0, 5, 1, 3, 6, 7] = out179 := by decide +kernel

end MarkedDeterminantCoverage6
