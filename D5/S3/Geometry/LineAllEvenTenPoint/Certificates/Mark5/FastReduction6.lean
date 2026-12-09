/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction6
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark5/FastReduction6.checked120
   digest: Kernel-checked exact fast sweep branches for mark 5. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage5

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out120 : List Schedule := []

theorem checked120 : fastSearch 5 10 [0, 3, 4, 2, 7, 5, 6, 1] = out120 := by decide +kernel

def out121 : List Schedule := []

theorem checked121 : fastSearch 5 10 [0, 3, 2, 7, 4, 5, 6, 1] = out121 := by decide +kernel

def out122 : List Schedule := []

theorem checked122 : fastSearch 5 10 [3, 0, 7, 4, 2, 5, 6, 1] = out122 := by decide +kernel

theorem next123 : fastNext 5 [0, 3, 2, 4, 7, 5, 1, 6] = [[[0, 3], [2, 4], [7], [5], [1], [6]], [[0, 3], [2], [4, 7], [5], [1], [6]], [[0], [3], [2, 4, 7], [5], [1], [6]], [[0, 3], [2], [4], [7], [5], [1, 6]], [[0], [3], [2, 4], [7], [5], [1, 6]], [[0], [3], [2], [4, 7], [5], [1, 6]], [[0, 3], [2, 4, 7], [5], [1, 6]]] := by decide +kernel

def out124 : List Schedule := []

theorem checked124 : fastSearch 5 11 [3, 0, 4, 2, 7, 5, 1, 6] = out124 := by decide +kernel

theorem next125 : fastNext 5 [0, 3, 2, 4, 1, 5, 7, 6] = [[[0, 3], [2, 4], [1], [5], [7], [6]], [[0], [3], [2], [4], [1, 5, 7], [6]], [[0, 3], [2, 4], [1, 5, 7], [6]]] := by decide +kernel

def out126 : List Schedule := []

theorem checked126 : fastSearch 5 12 [3, 0, 2, 5, 4, 1, 7, 6] = out126 := by decide +kernel

def out127 : List Schedule := []

theorem checked127 : fastSearch 5 11 [3, 2, 0, 4, 7, 1, 6, 5] = out127 := by decide +kernel

def out128 : List Schedule := []

theorem checked128 : fastSearch 5 11 [3, 0, 4, 2, 7, 1, 6, 5] = out128 := by decide +kernel

theorem next129 : fastNext 5 [3, 0, 2, 4, 1, 7, 6, 5] = [[[3], [0, 2, 4], [1], [7], [6], [5]], [[3], [0, 2], [4], [1, 7], [6], [5]], [[3], [0], [2, 4], [1, 7], [6], [5]]] := by decide +kernel

def out130 : List Schedule := []

theorem checked130 : fastSearch 5 12 [3, 0, 2, 1, 7, 6, 5, 4] = out130 := by decide +kernel

def out131 : List Schedule := []

theorem checked131 : fastSearch 5 12 [0, 3, 2, 7, 6, 5, 4, 1] = out131 := by decide +kernel

def out132 : List Schedule := []

theorem checked132 : fastSearch 5 12 [3, 0, 2, 7, 6, 5, 4, 1] = out132 := by decide +kernel

theorem next133 : fastNext 5 [0, 3, 2, 1, 4, 5, 6, 7] = [[[0, 3], [2], [1, 4], [5], [6], [7]], [[0], [3], [2], [1], [4, 5, 6], [7]], [[0, 3], [2], [1, 4, 5, 6], [7]], [[0, 3], [2], [1], [4], [5], [6, 7]], [[0], [3], [2], [1, 4], [5], [6, 7]], [[0, 3], [2], [1, 4, 5], [6, 7]], [[0, 3], [2], [1, 4], [5, 6, 7]], [[0, 3], [2], [1], [4, 5, 6, 7]], [[0], [3], [2], [1, 4, 5, 6, 7]], [[0, 3], [2], [1, 4, 5, 6, 7]]] := by decide +kernel

def out134 : List Schedule := []

theorem checked134 : fastSearch 5 11 [4, 1, 2, 3, 0, 5, 6, 7] = out134 := by decide +kernel

def out135 : List Schedule := []

theorem checked135 : fastSearch 5 11 [1, 4, 2, 0, 6, 5, 3, 7] = out135 := by decide +kernel

def out136 : List Schedule := []

theorem checked136 : fastSearch 5 11 [4, 1, 2, 6, 5, 3, 0, 7] = out136 := by decide +kernel

def out137 : List Schedule := []

theorem checked137 : fastSearch 5 11 [4, 1, 2, 0, 3, 5, 7, 6] = out137 := by decide +kernel

def out138 : List Schedule := []

theorem checked138 : fastSearch 5 11 [1, 4, 2, 3, 0, 5, 7, 6] = out138 := by decide +kernel

def out139 : List Schedule := []

theorem checked139 : fastSearch 5 11 [4, 1, 2, 5, 3, 0, 7, 6] = out139 := by decide +kernel

end MarkedDeterminantCoverage5
