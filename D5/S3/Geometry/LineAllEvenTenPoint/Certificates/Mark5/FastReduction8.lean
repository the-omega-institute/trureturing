/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction8
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction8.next160
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next160 : fastNext 5 [1, 0, 2, 4, 6, 5, 3, 7] = [[[1], [0, 2, 4], [6], [5], [3], [7]], [[1], [0, 2], [4, 6], [5], [3], [7]], [[1], [0], [2, 4, 6], [5], [3], [7]], [[1], [0, 2], [4], [6], [5], [3, 7]], [[1], [0], [2, 4], [6], [5], [3, 7]], [[1], [0], [2], [4, 6], [5], [3, 7]]] := by decide +kernel

def out161 : List Schedule := []

theorem checked161 : fastSearch 5 12 [1, 4, 2, 0, 6, 5, 3, 7] = out161 := by decide +kernel

def out162 : List Schedule := []

theorem checked162 : fastSearch 5 11 [2, 1, 4, 0, 3, 5, 7, 6] = out162 := by decide +kernel

def out163 : List Schedule := []

theorem checked163 : fastSearch 5 10 [2, 1, 4, 0, 7, 5, 3, 6] = out163 := by decide +kernel

def out164 : List Schedule := []

theorem checked164 : fastSearch 5 10 [2, 1, 0, 7, 4, 5, 3, 6] = out164 := by decide +kernel

def out165 : List Schedule := []

theorem checked165 : fastSearch 5 10 [1, 2, 7, 4, 0, 5, 3, 6] = out165 := by decide +kernel

def out166 : List Schedule := []

theorem checked166 : fastSearch 5 10 [2, 1, 0, 4, 7, 5, 6, 3] = out166 := by decide +kernel

def out167 : List Schedule := []

theorem checked167 : fastSearch 5 10 [1, 2, 4, 0, 7, 5, 6, 3] = out167 := by decide +kernel

def out168 : List Schedule := []

theorem checked168 : fastSearch 5 10 [1, 2, 0, 7, 4, 5, 6, 3] = out168 := by decide +kernel

def out169 : List Schedule := []

theorem checked169 : fastSearch 5 10 [2, 1, 7, 4, 0, 5, 6, 3] = out169 := by decide +kernel

theorem next170 : fastNext 5 [1, 2, 0, 4, 7, 5, 3, 6] = [[[1, 2], [0, 4], [7], [5], [3], [6]], [[1, 2], [0], [4, 7], [5], [3], [6]], [[1], [2], [0, 4, 7], [5], [3], [6]], [[1, 2], [0], [4], [7], [5], [3, 6]], [[1], [2], [0, 4], [7], [5], [3, 6]], [[1], [2], [0], [4, 7], [5], [3, 6]], [[1, 2], [0, 4, 7], [5], [3, 6]]] := by decide +kernel

def out171 : List Schedule := []

theorem checked171 : fastSearch 5 11 [2, 1, 4, 0, 7, 5, 3, 6] = out171 := by decide +kernel

theorem next172 : fastNext 5 [1, 2, 0, 4, 3, 5, 7, 6] = [[[1, 2], [0, 4], [3], [5], [7], [6]], [[1], [2], [0], [4], [3, 5, 7], [6]], [[1, 2], [0, 4], [3, 5, 7], [6]]] := by decide +kernel

def out173 : List Schedule := []

theorem checked173 : fastSearch 5 10 [4, 1, 3, 0, 2, 5, 7, 6] = out173 := by decide +kernel

def out174 : List Schedule := []

theorem checked174 : fastSearch 5 10 [1, 4, 0, 3, 7, 5, 2, 6] = out174 := by decide +kernel

def out175 : List Schedule := []

theorem checked175 : fastSearch 5 10 [4, 1, 3, 0, 7, 5, 2, 6] = out175 := by decide +kernel

theorem next176 : fastNext 5 [1, 4, 0, 3, 2, 5, 7, 6] = [[[1, 4], [0, 3], [2], [5], [7], [6]], [[1], [4], [0], [3], [2, 5, 7], [6]], [[1, 4], [0, 3], [2, 5, 7], [6]]] := by decide +kernel

def out177 : List Schedule := []

theorem checked177 : fastSearch 5 10 [1, 4, 0, 7, 2, 5, 3, 6] = out177 := by decide +kernel

def out178 : List Schedule := []

theorem checked178 : fastSearch 5 10 [1, 4, 0, 2, 7, 5, 6, 3] = out178 := by decide +kernel

def out179 : List Schedule := []

theorem checked179 : fastSearch 5 10 [1, 0, 4, 7, 2, 5, 6, 3] = out179 := by decide +kernel

end MarkedDeterminantCoverage5
