/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction9
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction9.checked180
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out180 : List Schedule := []

theorem checked180 : fastSearch 6 10 [2, 4, 5, 1, 0, 3, 6, 7] = out180 := by decide +kernel

def out181 : List Schedule := []

theorem checked181 : fastSearch 6 10 [2, 4, 5, 1, 0, 6, 3, 7] = out181 := by decide +kernel

def out182 : List Schedule := []

theorem checked182 : fastSearch 6 10 [2, 4, 5, 1, 0, 3, 7, 6] = out182 := by decide +kernel

def out183 : List Schedule := []

theorem checked183 : fastSearch 6 10 [2, 4, 0, 1, 5, 7, 6, 3] = out183 := by decide +kernel

def out184 : List Schedule := []

theorem checked184 : fastSearch 6 10 [4, 2, 1, 0, 5, 7, 6, 3] = out184 := by decide +kernel

def out185 : List Schedule := []

theorem checked185 : fastSearch 6 10 [4, 2, 0, 5, 1, 7, 6, 3] = out185 := by decide +kernel

def out186 : List Schedule := []

theorem checked186 : fastSearch 6 10 [2, 4, 5, 1, 0, 7, 6, 3] = out186 := by decide +kernel

def out187 : List Schedule := []

theorem checked187 : fastSearch 6 10 [4, 2, 5, 1, 0, 7, 6, 3] = out187 := by decide +kernel

theorem next188 : fastNext 6 [2, 4, 0, 1, 5, 3, 6, 7] = [[[2, 4], [0, 1], [5], [3], [6], [7]], [[2, 4], [0], [1, 5], [3], [6], [7]], [[2], [4], [0, 1, 5], [3], [6], [7]], [[2], [4], [0, 1, 5], [3, 6], [7]], [[2], [4], [0, 1, 5], [3], [6, 7]], [[2], [4], [0], [1], [5], [3, 6, 7]], [[2, 4], [0, 1], [5], [3, 6, 7]], [[2, 4], [0], [1, 5], [3, 6, 7]], [[2], [4], [0, 1, 5], [3, 6, 7]], [[2, 4], [0, 1, 5], [3, 6, 7]]] := by decide +kernel

def out189 : List Schedule := []

theorem checked189 : fastSearch 6 11 [2, 0, 4, 5, 3, 1, 6, 7] = out189 := by decide +kernel

def out190 : List Schedule := []

theorem checked190 : fastSearch 6 11 [2, 4, 0, 6, 5, 3, 1, 7] = out190 := by decide +kernel

def out191 : List Schedule := []

theorem checked191 : fastSearch 6 11 [2, 0, 4, 5, 3, 1, 7, 6] = out191 := by decide +kernel

def out192 : List Schedule := []

theorem checked192 : fastSearch 6 11 [2, 0, 4, 1, 3, 7, 6, 5] = out192 := by decide +kernel

def out193 : List Schedule := []

theorem checked193 : fastSearch 6 11 [2, 4, 0, 3, 1, 7, 6, 5] = out193 := by decide +kernel

def out194 : List Schedule := []

theorem checked194 : fastSearch 6 11 [2, 4, 0, 1, 7, 6, 5, 3] = out194 := by decide +kernel

def out195 : List Schedule := []

theorem checked195 : fastSearch 6 11 [2, 0, 4, 7, 6, 5, 3, 1] = out195 := by decide +kernel

def out196 : List Schedule := []

theorem checked196 : fastSearch 6 11 [2, 4, 0, 7, 6, 5, 3, 1] = out196 := by decide +kernel

theorem next197 : fastNext 6 [2, 0, 4, 1, 3, 5, 6, 7] = [[[2], [0, 4], [1, 3], [5], [6], [7]], [[2], [0, 4], [1], [3, 5], [6], [7]], [[2], [0], [4], [1, 3, 5], [6], [7]], [[2], [0, 4], [1, 3, 5, 6], [7]], [[2], [0], [4], [1, 3, 5], [6, 7]], [[2], [0], [4], [1], [3], [5, 6, 7]], [[2], [0, 4], [1, 3], [5, 6, 7]], [[2], [0, 4], [1], [3, 5, 6, 7]], [[2], [0], [4], [1, 3, 5, 6, 7]], [[2], [0, 4], [1, 3, 5, 6, 7]]] := by decide +kernel

def out198 : List Schedule := []

theorem checked198 : fastSearch 6 11 [2, 4, 1, 0, 5, 3, 6, 7] = out198 := by decide +kernel

def out199 : List Schedule := []

theorem checked199 : fastSearch 6 11 [2, 0, 5, 4, 1, 3, 6, 7] = out199 := by decide +kernel

end MarkedDeterminantCoverage6
