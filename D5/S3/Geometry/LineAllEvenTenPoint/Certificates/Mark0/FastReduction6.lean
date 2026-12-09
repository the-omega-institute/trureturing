/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction6
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction6.checked120
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out120 : List Schedule := []

theorem checked120 : fastSearch 0 10 [0, 4, 2, 6, 3, 5, 1, 7] = out120 := by decide +kernel

def out121 : List Schedule := []

theorem checked121 : fastSearch 0 10 [0, 2, 6, 4, 3, 5, 1, 7] = out121 := by decide +kernel

def out122 : List Schedule := []

theorem checked122 : fastSearch 0 10 [6, 4, 2, 0, 3, 5, 1, 7] = out122 := by decide +kernel

def out123 : List Schedule := []

theorem checked123 : fastSearch 0 10 [0, 4, 2, 6, 3, 1, 7, 5] = out123 := by decide +kernel

def out124 : List Schedule := []

theorem checked124 : fastSearch 0 10 [0, 2, 6, 4, 3, 1, 7, 5] = out124 := by decide +kernel

def out125 : List Schedule := []

theorem checked125 : fastSearch 0 10 [6, 4, 2, 0, 3, 1, 7, 5] = out125 := by decide +kernel

def out126 : List Schedule := []

theorem checked126 : fastSearch 0 10 [0, 2, 4, 6, 3, 7, 5, 1] = out126 := by decide +kernel

def out127 : List Schedule := []

theorem checked127 : fastSearch 0 10 [2, 0, 4, 6, 3, 7, 5, 1] = out127 := by decide +kernel

def out128 : List Schedule := []

theorem checked128 : fastSearch 0 10 [4, 2, 0, 6, 3, 7, 5, 1] = out128 := by decide +kernel

def out129 : List Schedule := []

theorem checked129 : fastSearch 0 10 [0, 6, 4, 2, 3, 7, 5, 1] = out129 := by decide +kernel

def out130 : List Schedule := []

theorem checked130 : fastSearch 0 10 [6, 4, 2, 0, 3, 7, 5, 1] = out130 := by decide +kernel

theorem next131 : fastNext 0 [0, 2, 4, 6, 3, 1, 5, 7] = [[[0], [2, 4, 6], [3], [1], [5], [7]], [[0], [2, 4], [6], [3], [1, 5], [7]], [[0], [2], [4, 6], [3], [1, 5], [7]], [[0, 2, 4, 6], [3], [1, 5], [7]], [[0], [2, 4], [6], [3], [1], [5, 7]], [[0], [2], [4, 6], [3], [1], [5, 7]], [[0, 2, 4, 6], [3], [1], [5, 7]], [[0], [2], [4], [6], [3], [1, 5, 7]], [[0, 2], [4], [6], [3], [1, 5, 7]], [[0, 2, 4], [6], [3], [1, 5, 7]], [[0], [2, 4, 6], [3], [1, 5, 7]], [[0, 2, 4, 6], [3], [1, 5, 7]]] := by decide +kernel

def out132 : List Schedule := []

theorem checked132 : fastSearch 0 11 [2, 0, 4, 6, 3, 1, 5, 7] = out132 := by decide +kernel

def out133 : List Schedule := []

theorem checked133 : fastSearch 0 11 [4, 2, 0, 6, 3, 1, 5, 7] = out133 := by decide +kernel

def out134 : List Schedule := []

theorem checked134 : fastSearch 0 11 [0, 4, 2, 1, 3, 6, 7, 5] = out134 := by decide +kernel

def out135 : List Schedule := []

theorem checked135 : fastSearch 0 11 [0, 2, 4, 3, 1, 6, 7, 5] = out135 := by decide +kernel

def out136 : List Schedule := []

theorem checked136 : fastSearch 0 11 [4, 2, 0, 3, 1, 6, 7, 5] = out136 := by decide +kernel

def out137 : List Schedule := []

theorem checked137 : fastSearch 0 10 [0, 4, 2, 1, 6, 7, 3, 5] = out137 := by decide +kernel

def out138 : List Schedule := []

theorem checked138 : fastSearch 0 9 [0, 6, 4, 2, 1, 7, 3, 5] = out138 := by decide +kernel

def out139 : List Schedule := []

theorem checked139 : fastSearch 0 9 [0, 4, 2, 6, 7, 1, 3, 5] = out139 := by decide +kernel

end MarkedDeterminantCoverage0
