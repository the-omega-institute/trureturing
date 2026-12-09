/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction9
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction9.checked180
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out180 : List Schedule := []

theorem checked180 : fastSearch 7 10 [3, 1, 6, 0, 4, 7, 5, 2] = out180 := by decide +kernel

theorem next181 : fastNext 7 [1, 3, 0, 6, 4, 2, 5, 7] = [[[1, 3], [0, 6], [4], [2], [5], [7]], [[1, 3], [0], [6], [4], [2, 5], [7]], [[1], [3], [0, 6], [4], [2, 5], [7]], [[1, 3], [0, 6], [4], [2, 5, 7]]] := by decide +kernel

def out182 : List Schedule := []

theorem checked182 : fastSearch 7 11 [1, 3, 4, 2, 0, 6, 7, 5] = out182 := by decide +kernel

def out183 : List Schedule := []

theorem checked183 : fastSearch 7 11 [3, 1, 2, 0, 6, 4, 7, 5] = out183 := by decide +kernel

def out184 : List Schedule := []

theorem checked184 : fastSearch 7 11 [1, 3, 0, 6, 4, 2, 7, 5] = out184 := by decide +kernel

def out185 : List Schedule := []

theorem checked185 : fastSearch 7 11 [1, 3, 6, 4, 2, 0, 7, 5] = out185 := by decide +kernel

def out186 : List Schedule := []

theorem checked186 : fastSearch 7 11 [3, 1, 6, 4, 2, 0, 7, 5] = out186 := by decide +kernel

theorem next187 : fastNext 7 [1, 3, 0, 2, 4, 6, 5, 7] = [[[1, 3], [0, 2], [4], [6], [5], [7]], [[1, 3], [0], [2, 4], [6], [5], [7]], [[1], [3], [0, 2, 4], [6], [5], [7]], [[1, 3], [0], [2], [4, 6], [5], [7]], [[1], [3], [0, 2], [4, 6], [5], [7]], [[1], [3], [0], [2, 4, 6], [5], [7]], [[1], [3], [0, 2, 4], [6], [5, 7]], [[1, 3], [0, 2], [4, 6], [5, 7]], [[1], [3], [0], [2, 4, 6], [5, 7]], [[1], [3], [0, 2, 4, 6], [5, 7]], [[1, 3], [0, 2, 4, 6], [5, 7]]] := by decide +kernel

def out188 : List Schedule := []

theorem checked188 : fastSearch 7 11 [1, 4, 3, 0, 2, 6, 5, 7] = out188 := by decide +kernel

def out189 : List Schedule := []

theorem checked189 : fastSearch 7 10 [3, 1, 0, 6, 4, 2, 5, 7] = out189 := by decide +kernel

def out190 : List Schedule := []

theorem checked190 : fastSearch 7 10 [1, 3, 6, 4, 0, 2, 5, 7] = out190 := by decide +kernel

def out191 : List Schedule := []

theorem checked191 : fastSearch 7 10 [3, 1, 0, 4, 6, 5, 2, 7] = out191 := by decide +kernel

def out192 : List Schedule := []

theorem checked192 : fastSearch 7 10 [1, 3, 4, 0, 6, 5, 2, 7] = out192 := by decide +kernel

def out193 : List Schedule := []

theorem checked193 : fastSearch 7 10 [1, 3, 0, 6, 4, 5, 2, 7] = out193 := by decide +kernel

def out194 : List Schedule := []

theorem checked194 : fastSearch 7 10 [3, 1, 6, 4, 0, 5, 2, 7] = out194 := by decide +kernel

def out195 : List Schedule := []

theorem checked195 : fastSearch 7 10 [1, 3, 6, 4, 0, 2, 7, 5] = out195 := by decide +kernel

def out196 : List Schedule := []

theorem checked196 : fastSearch 7 10 [3, 1, 4, 0, 6, 7, 5, 2] = out196 := by decide +kernel

def out197 : List Schedule := []

theorem checked197 : fastSearch 7 10 [3, 1, 0, 6, 4, 7, 5, 2] = out197 := by decide +kernel

def out198 : List Schedule := []

theorem checked198 : fastSearch 7 10 [1, 3, 6, 4, 0, 7, 5, 2] = out198 := by decide +kernel

def out199 : List Schedule := []

theorem checked199 : fastSearch 7 10 [3, 1, 6, 4, 0, 7, 5, 2] = out199 := by decide +kernel

end MarkedDeterminantCoverage7
