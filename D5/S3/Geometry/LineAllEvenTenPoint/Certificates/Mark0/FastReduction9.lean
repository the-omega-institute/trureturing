/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction9
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction9.checked180
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out180 : List Schedule := []

theorem checked180 : fastSearch 0 11 [4, 2, 0, 1, 7, 5, 3, 6] = out180 := by decide +kernel

def out181 : List Schedule := []

theorem checked181 : fastSearch 0 11 [2, 0, 4, 7, 5, 3, 1, 6] = out181 := by decide +kernel

def out182 : List Schedule := []

theorem checked182 : fastSearch 0 11 [4, 2, 0, 7, 5, 3, 1, 6] = out182 := by decide +kernel

theorem next183 : fastNext 0 [0, 2, 4, 1, 3, 5, 7, 6] = [[[0], [2, 4], [1, 3], [5], [7], [6]], [[0], [2, 4], [1], [3, 5], [7], [6]], [[0], [2], [4], [1, 3, 5], [7], [6]], [[0, 2], [4], [1, 3, 5], [7], [6]], [[0, 2, 4], [1, 3, 5], [7], [6]], [[0], [2, 4], [1], [3], [5, 7], [6]], [[0], [2], [4], [1, 3], [5, 7], [6]], [[0, 2, 4], [1, 3], [5, 7], [6]], [[0], [2], [4], [1], [3, 5, 7], [6]], [[0, 2], [4], [1], [3, 5, 7], [6]], [[0, 2, 4], [1], [3, 5, 7], [6]], [[0, 2], [4], [1, 3, 5, 7], [6]], [[0, 2, 4], [1, 3, 5, 7], [6]]] := by decide +kernel

def out184 : List Schedule := []

theorem checked184 : fastSearch 0 11 [0, 2, 5, 4, 1, 3, 7, 6] = out184 := by decide +kernel

def out185 : List Schedule := []

theorem checked185 : fastSearch 0 11 [2, 0, 5, 4, 1, 3, 7, 6] = out185 := by decide +kernel

def out186 : List Schedule := []

theorem checked186 : fastSearch 0 10 [0, 4, 2, 1, 7, 5, 3, 6] = out186 := by decide +kernel

def out187 : List Schedule := []

theorem checked187 : fastSearch 0 10 [0, 2, 4, 7, 5, 1, 3, 6] = out187 := by decide +kernel

def out188 : List Schedule := []

theorem checked188 : fastSearch 0 10 [2, 0, 4, 7, 5, 1, 3, 6] = out188 := by decide +kernel

def out189 : List Schedule := []

theorem checked189 : fastSearch 0 10 [4, 2, 0, 7, 5, 1, 3, 6] = out189 := by decide +kernel

def out190 : List Schedule := []

theorem checked190 : fastSearch 0 10 [0, 4, 2, 1, 5, 7, 6, 3] = out190 := by decide +kernel

def out191 : List Schedule := []

theorem checked191 : fastSearch 0 10 [0, 2, 4, 5, 1, 7, 6, 3] = out191 := by decide +kernel

def out192 : List Schedule := []

theorem checked192 : fastSearch 0 10 [4, 2, 0, 5, 1, 7, 6, 3] = out192 := by decide +kernel

def out193 : List Schedule := []

theorem checked193 : fastSearch 0 10 [0, 2, 4, 1, 7, 5, 6, 3] = out193 := by decide +kernel

def out194 : List Schedule := []

theorem checked194 : fastSearch 0 10 [4, 2, 0, 1, 7, 5, 6, 3] = out194 := by decide +kernel

def out195 : List Schedule := []

theorem checked195 : fastSearch 0 10 [0, 4, 2, 7, 5, 1, 6, 3] = out195 := by decide +kernel

def out196 : List Schedule := []

theorem checked196 : fastSearch 0 10 [4, 2, 0, 7, 5, 1, 6, 3] = out196 := by decide +kernel

theorem next197 : fastNext 0 [0, 2, 4, 1, 5, 7, 3, 6] = [[[0], [2, 4], [1, 5], [7], [3], [6]], [[0], [2, 4], [1], [5, 7], [3], [6]], [[0], [2], [4], [1, 5, 7], [3], [6]], [[0, 2], [4], [1, 5, 7], [3], [6]], [[0, 2, 4], [1, 5, 7], [3], [6]], [[0], [2, 4], [1], [5], [7], [3, 6]], [[0], [2], [4], [1, 5], [7], [3, 6]], [[0, 2, 4], [1, 5], [7], [3, 6]], [[0], [2], [4], [1], [5, 7], [3, 6]], [[0, 2, 4], [1], [5, 7], [3, 6]], [[0], [2, 4], [1, 5, 7], [3, 6]], [[0, 2, 4], [1, 5, 7], [3, 6]]] := by decide +kernel

def out198 : List Schedule := []

theorem checked198 : fastSearch 0 10 [0, 2, 5, 1, 7, 4, 3, 6] = out198 := by decide +kernel

def out199 : List Schedule := []

theorem checked199 : fastSearch 0 10 [0, 2, 5, 1, 4, 7, 6, 3] = out199 := by decide +kernel

end MarkedDeterminantCoverage0
