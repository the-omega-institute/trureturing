/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction6
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark6/FastReduction6.next120
   digest: Kernel-checked exact fast sweep branches for mark 6. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage6

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem next120 : fastNext 6 [1, 4, 2, 0, 3, 5, 6, 7] = [[[1, 4], [2], [0, 3], [5], [6], [7]], [[1, 4], [2], [0], [3, 5], [6], [7]], [[1], [4], [2], [0, 3, 5], [6], [7]], [[1, 4], [2], [0, 3, 5, 6], [7]], [[1], [4], [2], [0, 3, 5], [6, 7]], [[1], [4], [2], [0], [3], [5, 6, 7]], [[1, 4], [2], [0, 3], [5, 6, 7]], [[1, 4], [2], [0], [3, 5, 6, 7]], [[1], [4], [2], [0, 3, 5, 6, 7]], [[1, 4], [2], [0, 3, 5, 6, 7]]] := by decide +kernel

def out121 : List Schedule := []

theorem checked121 : fastSearch 6 11 [2, 1, 4, 0, 5, 3, 6, 7] = out121 := by decide +kernel

def out122 : List Schedule := []

theorem checked122 : fastSearch 6 11 [2, 1, 0, 5, 4, 3, 6, 7] = out122 := by decide +kernel

def out123 : List Schedule := []

theorem checked123 : fastSearch 6 11 [1, 2, 5, 4, 0, 3, 6, 7] = out123 := by decide +kernel

def out124 : List Schedule := []

theorem checked124 : fastSearch 6 11 [1, 2, 5, 4, 0, 6, 3, 7] = out124 := by decide +kernel

def out125 : List Schedule := []

theorem checked125 : fastSearch 6 10 [5, 2, 1, 4, 0, 3, 7, 6] = out125 := by decide +kernel

def out126 : List Schedule := []

theorem checked126 : fastSearch 6 10 [2, 1, 5, 4, 3, 0, 7, 6] = out126 := by decide +kernel

def out127 : List Schedule := []

theorem checked127 : fastSearch 6 10 [1, 5, 2, 4, 3, 0, 7, 6] = out127 := by decide +kernel

def out128 : List Schedule := []

theorem checked128 : fastSearch 6 10 [2, 1, 5, 4, 0, 7, 3, 6] = out128 := by decide +kernel

def out129 : List Schedule := []

theorem checked129 : fastSearch 6 10 [1, 5, 2, 4, 0, 7, 3, 6] = out129 := by decide +kernel

def out130 : List Schedule := []

theorem checked130 : fastSearch 6 10 [1, 2, 5, 4, 7, 3, 0, 6] = out130 := by decide +kernel

def out131 : List Schedule := []

theorem checked131 : fastSearch 6 10 [5, 2, 1, 4, 7, 3, 0, 6] = out131 := by decide +kernel

theorem next132 : fastNext 6 [1, 2, 5, 4, 0, 3, 7, 6] = [[[1, 2, 5], [4], [0], [3], [7], [6]], [[1, 2], [5], [4], [0, 3], [7], [6]], [[1], [2, 5], [4], [0, 3], [7], [6]], [[1, 2], [5], [4], [0], [3, 7], [6]], [[1], [2, 5], [4], [0], [3, 7], [6]], [[1], [2], [5], [4], [0, 3, 7], [6]], [[1, 2, 5], [4], [0, 3, 7], [6]]] := by decide +kernel

def out133 : List Schedule := []

theorem checked133 : fastSearch 6 11 [1, 2, 0, 4, 5, 7, 6, 3] = out133 := by decide +kernel

def out134 : List Schedule := []

theorem checked134 : fastSearch 6 11 [2, 1, 4, 0, 5, 7, 6, 3] = out134 := by decide +kernel

def out135 : List Schedule := []

theorem checked135 : fastSearch 6 11 [2, 1, 0, 5, 4, 7, 6, 3] = out135 := by decide +kernel

def out136 : List Schedule := []

theorem checked136 : fastSearch 6 11 [1, 2, 5, 4, 0, 7, 6, 3] = out136 := by decide +kernel

def out137 : List Schedule := []

theorem checked137 : fastSearch 6 11 [2, 1, 5, 4, 0, 7, 6, 3] = out137 := by decide +kernel

theorem next138 : fastNext 6 [1, 2, 0, 4, 5, 3, 6, 7] = [[[1, 2], [0, 4], [5], [3], [6], [7]], [[1, 2], [0], [4, 5], [3], [6], [7]], [[1], [2], [0, 4, 5], [3], [6], [7]], [[1], [2], [0, 4, 5], [3, 6], [7]], [[1], [2], [0, 4, 5], [3], [6, 7]], [[1], [2], [0], [4], [5], [3, 6, 7]], [[1, 2], [0, 4], [5], [3, 6, 7]], [[1, 2], [0], [4, 5], [3, 6, 7]], [[1], [2], [0, 4, 5], [3, 6, 7]], [[1, 2], [0, 4, 5], [3, 6, 7]]] := by decide +kernel

def out139 : List Schedule := []

theorem checked139 : fastSearch 6 10 [4, 1, 5, 0, 2, 3, 6, 7] = out139 := by decide +kernel

end MarkedDeterminantCoverage6
