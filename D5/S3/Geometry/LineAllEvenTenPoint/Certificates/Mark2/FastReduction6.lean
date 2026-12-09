/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction6
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark2/FastReduction6.checked120
   digest: Kernel-checked exact fast sweep branches for mark 2. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage2

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out120 : List Schedule := []

theorem checked120 : fastSearch 2 11 [1, 5, 2, 0, 7, 4, 3, 6] = out120 := by decide +kernel

theorem next121 : fastNext 2 [1, 0, 2, 5, 3, 4, 7, 6] = [[[1], [0, 2, 5], [3], [4], [7], [6]], [[1], [0], [2], [5], [3, 4, 7], [6]], [[1], [0, 2], [5], [3, 4, 7], [6]], [[1], [0], [2, 5], [3, 4, 7], [6]], [[1], [0, 2, 5], [3, 4, 7], [6]]] := by decide +kernel

def out122 : List Schedule := []

theorem checked122 : fastSearch 2 12 [1, 5, 3, 2, 0, 4, 7, 6] = out122 := by decide +kernel

def out123 : List Schedule := []

theorem checked123 : fastSearch 2 12 [1, 0, 2, 3, 5, 7, 6, 4] = out123 := by decide +kernel

def out124 : List Schedule := []

theorem checked124 : fastSearch 2 12 [1, 2, 0, 3, 5, 7, 6, 4] = out124 := by decide +kernel

def out125 : List Schedule := []

theorem checked125 : fastSearch 2 12 [1, 0, 3, 2, 5, 7, 6, 4] = out125 := by decide +kernel

def out126 : List Schedule := []

theorem checked126 : fastSearch 2 12 [1, 3, 2, 0, 5, 7, 6, 4] = out126 := by decide +kernel

def out127 : List Schedule := []

theorem checked127 : fastSearch 2 12 [1, 0, 5, 3, 2, 7, 6, 4] = out127 := by decide +kernel

def out128 : List Schedule := []

theorem checked128 : fastSearch 2 12 [1, 5, 3, 2, 0, 7, 6, 4] = out128 := by decide +kernel

theorem next129 : fastNext 2 [1, 0, 2, 3, 5, 4, 6, 7] = [[[1], [0, 2, 3], [5], [4], [6], [7]], [[1], [0], [2], [3, 5], [4, 6], [7]], [[1], [0, 2, 3, 5], [4, 6], [7]], [[1], [0], [2], [3, 5], [4], [6, 7]], [[1], [0, 2, 3, 5], [4], [6, 7]], [[1], [0], [2], [3], [5], [4, 6, 7]], [[1], [0, 2], [3], [5], [4, 6, 7]], [[1], [0], [2, 3], [5], [4, 6, 7]], [[1], [0, 2, 3], [5], [4, 6, 7]], [[1], [0], [2, 3, 5], [4, 6, 7]], [[1], [0, 2, 3, 5], [4, 6, 7]]] := by decide +kernel

def out130 : List Schedule := []

theorem checked130 : fastSearch 2 13 [3, 2, 1, 0, 5, 4, 6, 7] = out130 := by decide +kernel

def out131 : List Schedule := []

theorem checked131 : fastSearch 2 11 [5, 0, 2, 4, 1, 3, 6, 7] = out131 := by decide +kernel

def out132 : List Schedule := []

theorem checked132 : fastSearch 2 11 [5, 0, 2, 1, 4, 6, 3, 7] = out132 := by decide +kernel

def out133 : List Schedule := []

theorem checked133 : fastSearch 2 11 [0, 5, 2, 4, 1, 6, 3, 7] = out133 := by decide +kernel

def out134 : List Schedule := []

theorem checked134 : fastSearch 2 11 [5, 0, 2, 1, 4, 3, 7, 6] = out134 := by decide +kernel

def out135 : List Schedule := []

theorem checked135 : fastSearch 2 11 [0, 5, 2, 4, 1, 3, 7, 6] = out135 := by decide +kernel

def out136 : List Schedule := []

theorem checked136 : fastSearch 2 11 [0, 5, 2, 1, 4, 7, 6, 3] = out136 := by decide +kernel

def out137 : List Schedule := []

theorem checked137 : fastSearch 2 11 [5, 0, 2, 4, 1, 7, 6, 3] = out137 := by decide +kernel

theorem next138 : fastNext 2 [0, 5, 2, 1, 4, 3, 6, 7] = [[[0, 5], [2], [1, 4], [3], [6], [7]], [[0, 5], [2], [1], [4], [3, 6], [7]], [[0], [5], [2], [1, 4], [3, 6], [7]], [[0, 5], [2], [1], [4], [3], [6, 7]], [[0], [5], [2], [1, 4], [3], [6, 7]], [[0], [5], [2], [1], [4], [3, 6, 7]], [[0, 5], [2], [1, 4], [3, 6, 7]]] := by decide +kernel

def out139 : List Schedule := []

theorem checked139 : fastSearch 2 11 [1, 5, 2, 0, 4, 6, 3, 7] = out139 := by decide +kernel

end MarkedDeterminantCoverage2
