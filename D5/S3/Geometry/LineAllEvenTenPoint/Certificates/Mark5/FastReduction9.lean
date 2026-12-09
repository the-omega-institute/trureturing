/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction9
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction9.next180
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next180 : fastNext 5 [1, 0, 4, 2, 7, 5, 3, 6] = [[[1], [0, 4], [2, 7], [5], [3], [6]], [[1], [0, 4], [2], [7], [5], [3, 6]], [[1], [0], [4], [2, 7], [5], [3, 6]]] := by decide +kernel

def out181 : List Schedule := []

theorem checked181 : fastSearch 5 11 [1, 4, 0, 7, 5, 3, 2, 6] = out181 := by decide +kernel

theorem next182 : fastNext 5 [1, 0, 4, 2, 3, 5, 7, 6] = [[[1], [0, 4], [2, 3], [5], [7], [6]], [[1], [0], [4], [2], [3, 5, 7], [6]], [[1], [0, 4], [2, 3, 5, 7], [6]]] := by decide +kernel

def out183 : List Schedule := []

theorem checked183 : fastSearch 5 12 [1, 4, 2, 0, 3, 7, 6, 5] = out183 := by decide +kernel

def out184 : List Schedule := []

theorem checked184 : fastSearch 5 12 [1, 2, 0, 4, 7, 6, 5, 3] = out184 := by decide +kernel

def out185 : List Schedule := []

theorem checked185 : fastSearch 5 12 [1, 0, 4, 2, 7, 6, 5, 3] = out185 := by decide +kernel

def out186 : List Schedule := []

theorem checked186 : fastSearch 5 12 [1, 4, 2, 0, 7, 6, 5, 3] = out186 := by decide +kernel

theorem next187 : fastNext 5 [1, 0, 2, 4, 3, 5, 6, 7] = [[[1], [0, 2, 4], [3], [5], [6], [7]], [[1], [0, 2, 4], [3, 5], [6], [7]], [[1], [0, 2, 4], [3], [5, 6], [7]], [[1], [0], [2], [4], [3, 5, 6], [7]], [[1], [0, 2, 4], [3, 5, 6], [7]], [[1], [0, 2], [4], [3], [5], [6, 7]], [[1], [0], [2, 4], [3], [5], [6, 7]], [[1], [0, 2, 4], [3], [5, 6, 7]], [[1], [0, 2], [4], [3, 5, 6, 7]], [[1], [0], [2, 4], [3, 5, 6, 7]], [[1], [0, 2, 4], [3, 5, 6, 7]]] := by decide +kernel

def out188 : List Schedule := []

theorem checked188 : fastSearch 5 10 [4, 2, 3, 0, 1, 5, 6, 7] = out188 := by decide +kernel

def out189 : List Schedule := []

theorem checked189 : fastSearch 5 10 [2, 4, 0, 3, 6, 5, 1, 7] = out189 := by decide +kernel

def out190 : List Schedule := []

theorem checked190 : fastSearch 5 10 [4, 2, 3, 0, 6, 5, 1, 7] = out190 := by decide +kernel

def out191 : List Schedule := []

theorem checked191 : fastSearch 5 10 [4, 2, 0, 3, 1, 5, 7, 6] = out191 := by decide +kernel

def out192 : List Schedule := []

theorem checked192 : fastSearch 5 10 [2, 4, 3, 0, 1, 5, 7, 6] = out192 := by decide +kernel

def out193 : List Schedule := []

theorem checked193 : fastSearch 5 10 [4, 2, 3, 0, 5, 1, 7, 6] = out193 := by decide +kernel

def out194 : List Schedule := []

theorem checked194 : fastSearch 5 10 [4, 2, 3, 0, 1, 7, 6, 5] = out194 := by decide +kernel

def out195 : List Schedule := []

theorem checked195 : fastSearch 5 10 [4, 2, 0, 3, 7, 6, 5, 1] = out195 := by decide +kernel

def out196 : List Schedule := []

theorem checked196 : fastSearch 5 10 [2, 4, 3, 0, 7, 6, 5, 1] = out196 := by decide +kernel

def out197 : List Schedule := []

theorem checked197 : fastSearch 5 10 [4, 2, 3, 0, 7, 6, 5, 1] = out197 := by decide +kernel

theorem next198 : fastNext 5 [2, 4, 0, 3, 1, 5, 6, 7] = [[[2, 4], [0, 3], [1], [5], [6], [7]], [[2], [4], [0], [3], [1, 5, 6], [7]], [[2, 4], [0, 3], [1, 5, 6], [7]], [[2, 4], [0], [3], [1], [5], [6, 7]], [[2], [4], [0, 3], [1], [5], [6, 7]], [[2, 4], [0, 3], [1, 5], [6, 7]], [[2, 4], [0, 3], [1], [5, 6, 7]], [[2, 4], [0], [3], [1, 5, 6, 7]], [[2], [4], [0, 3], [1, 5, 6, 7]], [[2, 4], [0, 3], [1, 5, 6, 7]]] := by decide +kernel

def out199 : List Schedule := []

theorem checked199 : fastSearch 5 10 [2, 4, 0, 6, 1, 5, 3, 7] = out199 := by decide +kernel

end MarkedDeterminantCoverage5
