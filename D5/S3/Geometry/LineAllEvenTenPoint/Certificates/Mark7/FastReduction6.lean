/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction6
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction6.checked120
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out120 : List Schedule := []

theorem checked120 : fastSearch 7 10 [3, 1, 5, 0, 4, 2, 6, 7] = out120 := by decide +kernel

def out121 : List Schedule := []

theorem checked121 : fastSearch 7 10 [3, 1, 5, 0, 2, 6, 4, 7] = out121 := by decide +kernel

def out122 : List Schedule := []

theorem checked122 : fastSearch 7 10 [3, 1, 0, 5, 6, 4, 2, 7] = out122 := by decide +kernel

def out123 : List Schedule := []

theorem checked123 : fastSearch 7 10 [3, 1, 5, 0, 7, 6, 4, 2] = out123 := by decide +kernel

theorem next124 : fastNext 7 [3, 1, 0, 5, 2, 4, 6, 7] = [[[3], [1], [0, 5], [2, 4], [6], [7]], [[3], [1], [0, 5], [2], [4, 6], [7]], [[3], [1], [0], [5], [2, 4, 6], [7]], [[3], [1], [0, 5], [2, 4, 6, 7]]] := by decide +kernel

def out125 : List Schedule := []

theorem checked125 : fastSearch 7 10 [5, 3, 1, 2, 0, 4, 6, 7] = out125 := by decide +kernel

def out126 : List Schedule := []

theorem checked126 : fastSearch 7 10 [3, 1, 5, 2, 4, 0, 6, 7] = out126 := by decide +kernel

def out127 : List Schedule := []

theorem checked127 : fastSearch 7 10 [1, 5, 3, 2, 4, 0, 6, 7] = out127 := by decide +kernel

def out128 : List Schedule := []

theorem checked128 : fastSearch 7 10 [3, 1, 5, 2, 0, 6, 4, 7] = out128 := by decide +kernel

def out129 : List Schedule := []

theorem checked129 : fastSearch 7 10 [1, 5, 3, 2, 0, 6, 4, 7] = out129 := by decide +kernel

def out130 : List Schedule := []

theorem checked130 : fastSearch 7 10 [1, 3, 5, 2, 6, 4, 0, 7] = out130 := by decide +kernel

def out131 : List Schedule := []

theorem checked131 : fastSearch 7 10 [5, 3, 1, 2, 6, 4, 0, 7] = out131 := by decide +kernel

def out132 : List Schedule := []

theorem checked132 : fastSearch 7 10 [5, 3, 1, 2, 0, 4, 7, 6] = out132 := by decide +kernel

def out133 : List Schedule := []

theorem checked133 : fastSearch 7 10 [5, 3, 1, 2, 0, 7, 6, 4] = out133 := by decide +kernel

def out134 : List Schedule := []

theorem checked134 : fastSearch 7 10 [3, 1, 5, 2, 7, 6, 4, 0] = out134 := by decide +kernel

def out135 : List Schedule := []

theorem checked135 : fastSearch 7 10 [1, 5, 3, 2, 7, 6, 4, 0] = out135 := by decide +kernel

def out136 : List Schedule := []

theorem checked136 : fastSearch 7 10 [5, 3, 1, 2, 7, 6, 4, 0] = out136 := by decide +kernel

theorem next137 : fastNext 7 [1, 3, 5, 2, 0, 4, 6, 7] = [[[1, 3, 5], [2], [0], [4], [6], [7]], [[1, 3], [5], [2], [0, 4], [6], [7]], [[1], [3, 5], [2], [0, 4], [6], [7]], [[1, 3], [5], [2], [0], [4, 6], [7]], [[1], [3, 5], [2], [0], [4, 6], [7]], [[1], [3], [5], [2], [0, 4, 6], [7]], [[1, 3, 5], [2], [0, 4, 6], [7]], [[1, 3, 5], [2], [0], [4], [6, 7]], [[1, 3, 5], [2], [0], [4, 6, 7]], [[1, 3], [5], [2], [0, 4, 6, 7]], [[1], [3, 5], [2], [0, 4, 6, 7]], [[1, 3, 5], [2], [0, 4, 6, 7]]] := by decide +kernel

def out138 : List Schedule := []

theorem checked138 : fastSearch 7 11 [3, 1, 0, 2, 5, 6, 4, 7] = out138 := by decide +kernel

def out139 : List Schedule := []

theorem checked139 : fastSearch 7 11 [1, 3, 2, 0, 5, 6, 4, 7] = out139 := by decide +kernel

end MarkedDeterminantCoverage7
