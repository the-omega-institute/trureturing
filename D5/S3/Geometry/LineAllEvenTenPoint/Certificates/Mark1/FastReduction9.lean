/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction9
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction9.checked180
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out180 : List Schedule := []

theorem checked180 : fastSearch 1 10 [1, 2, 5, 4, 0, 7, 6, 3] = out180 := by decide +kernel

def out181 : List Schedule := []

theorem checked181 : fastSearch 1 10 [5, 2, 1, 4, 0, 7, 6, 3] = out181 := by decide +kernel

def out182 : List Schedule := []

theorem checked182 : fastSearch 1 10 [1, 2, 5, 0, 7, 4, 6, 3] = out182 := by decide +kernel

def out183 : List Schedule := []

theorem checked183 : fastSearch 1 10 [5, 2, 1, 0, 7, 4, 6, 3] = out183 := by decide +kernel

def out184 : List Schedule := []

theorem checked184 : fastSearch 1 10 [1, 5, 2, 7, 4, 0, 6, 3] = out184 := by decide +kernel

def out185 : List Schedule := []

theorem checked185 : fastSearch 1 10 [5, 2, 1, 7, 4, 0, 6, 3] = out185 := by decide +kernel

theorem next186 : fastNext 1 [1, 2, 5, 0, 4, 7, 3, 6] = [[[1], [2, 5], [0, 4], [7], [3], [6]], [[1], [2, 5], [0], [4, 7], [3], [6]], [[1], [2], [5], [0, 4, 7], [3], [6]], [[1, 2], [5], [0, 4, 7], [3], [6]], [[1, 2, 5], [0, 4, 7], [3], [6]], [[1], [2, 5], [0], [4], [7], [3, 6]], [[1], [2], [5], [0, 4], [7], [3, 6]], [[1, 2, 5], [0, 4], [7], [3, 6]], [[1], [2], [5], [0], [4, 7], [3, 6]], [[1, 2, 5], [0], [4, 7], [3, 6]], [[1], [2, 5], [0, 4, 7], [3, 6]], [[1, 2, 5], [0, 4, 7], [3, 6]]] := by decide +kernel

theorem next187 : fastNext 1 [1, 2, 0, 5, 4, 3, 7, 6] = [[[1], [2], [0, 5], [4], [3, 7], [6]]] := by decide +kernel

def out188 : List Schedule := []

theorem checked188 : fastSearch 1 11 [1, 5, 0, 4, 2, 3, 7, 6] = out188 := by decide +kernel

def out189 : List Schedule := []

theorem checked189 : fastSearch 1 10 [1, 5, 4, 2, 0, 7, 3, 6] = out189 := by decide +kernel

def out190 : List Schedule := []

theorem checked190 : fastSearch 1 10 [5, 1, 4, 2, 0, 7, 3, 6] = out190 := by decide +kernel

def out191 : List Schedule := []

theorem checked191 : fastSearch 1 10 [1, 5, 0, 7, 4, 2, 3, 6] = out191 := by decide +kernel

def out192 : List Schedule := []

theorem checked192 : fastSearch 1 10 [5, 1, 0, 7, 4, 2, 3, 6] = out192 := by decide +kernel

def out193 : List Schedule := []

theorem checked193 : fastSearch 1 10 [5, 1, 7, 4, 2, 0, 3, 6] = out193 := by decide +kernel

def out194 : List Schedule := []

theorem checked194 : fastSearch 1 10 [1, 5, 0, 4, 2, 7, 6, 3] = out194 := by decide +kernel

def out195 : List Schedule := []

theorem checked195 : fastSearch 1 10 [1, 5, 0, 2, 7, 4, 6, 3] = out195 := by decide +kernel

def out196 : List Schedule := []

theorem checked196 : fastSearch 1 10 [5, 1, 2, 0, 7, 4, 6, 3] = out196 := by decide +kernel

def out197 : List Schedule := []

theorem checked197 : fastSearch 1 10 [5, 1, 7, 4, 2, 0, 6, 3] = out197 := by decide +kernel

theorem next198 : fastNext 1 [1, 5, 0, 2, 4, 7, 3, 6] = [[[1], [5], [0, 2, 4], [7], [3], [6]], [[1, 5], [0, 2, 4], [7], [3], [6]], [[1], [5], [0, 2], [4, 7], [3], [6]], [[1], [5], [0], [2, 4, 7], [3], [6]], [[1, 5], [0], [2, 4, 7], [3], [6]], [[1, 5], [0, 2, 4, 7], [3], [6]], [[1], [5], [0, 2], [4], [7], [3, 6]], [[1], [5], [0], [2, 4], [7], [3, 6]], [[1], [5], [0], [2], [4, 7], [3, 6]], [[1, 5], [0, 2], [4, 7], [3, 6]], [[1, 5], [0, 2, 4, 7], [3, 6]]] := by decide +kernel

def out199 : List Schedule := []

theorem checked199 : fastSearch 1 10 [1, 5, 0, 4, 7, 2, 3, 6] = out199 := by decide +kernel

end MarkedDeterminantCoverage1
