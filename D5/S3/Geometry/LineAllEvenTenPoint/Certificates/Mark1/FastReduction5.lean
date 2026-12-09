/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction5
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark1/FastReduction5.checked100
   digest: Kernel-checked exact fast sweep branches for mark 1. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage1

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out100 : List Schedule := []

theorem checked100 : fastSearch 1 10 [6, 5, 3, 1, 0, 7, 2, 4] = out100 := by decide +kernel

theorem next101 : fastNext 1 [0, 1, 3, 5, 6, 2, 7, 4] = [[[0, 1, 3], [5], [6], [2], [7], [4]], [[0], [1], [3, 5, 6], [2], [7], [4]], [[0, 1], [3, 5, 6], [2], [7], [4]], [[0, 1, 3, 5, 6], [2], [7], [4]], [[0], [1], [3, 5], [6], [2, 7], [4]], [[0, 1, 3, 5], [6], [2, 7], [4]], [[0], [1], [3], [5, 6], [2, 7], [4]], [[0, 1, 3], [5, 6], [2, 7], [4]], [[0], [1, 3, 5, 6], [2, 7], [4]], [[0, 1, 3, 5, 6], [2, 7], [4]]] := by decide +kernel

def out102 : List Schedule := []

theorem checked102 : fastSearch 1 11 [3, 1, 0, 5, 6, 2, 7, 4] = out102 := by decide +kernel

def out103 : List Schedule := []

theorem checked103 : fastSearch 1 10 [1, 5, 0, 6, 3, 2, 7, 4] = out103 := by decide +kernel

def out104 : List Schedule := []

theorem checked104 : fastSearch 1 10 [1, 5, 0, 3, 6, 7, 2, 4] = out104 := by decide +kernel

def out105 : List Schedule := []

theorem checked105 : fastSearch 1 10 [1, 0, 5, 6, 3, 7, 2, 4] = out105 := by decide +kernel

theorem next106 : fastNext 1 [1, 0, 5, 3, 6, 2, 7, 4] = [[[1], [0, 5], [3, 6], [2], [7], [4]], [[1], [0, 5], [3], [6], [2, 7], [4]], [[1], [0], [5], [3, 6], [2, 7], [4]]] := by decide +kernel

def out107 : List Schedule := []

theorem checked107 : fastSearch 1 11 [0, 5, 3, 1, 6, 2, 7, 4] = out107 := by decide +kernel

def out108 : List Schedule := []

theorem checked108 : fastSearch 1 11 [5, 3, 1, 0, 6, 2, 7, 4] = out108 := by decide +kernel

theorem next109 : fastNext 1 [0, 1, 3, 5, 2, 6, 4, 7] = [[[0, 1, 3], [5], [2], [6], [4], [7]], [[0], [1], [3, 5], [2, 6], [4], [7]], [[0, 1, 3, 5], [2, 6], [4], [7]], [[0], [1], [3, 5], [2], [6], [4, 7]], [[0, 1, 3, 5], [2], [6], [4, 7]], [[0], [1], [3], [5], [2, 6], [4, 7]], [[0, 1, 3], [5], [2, 6], [4, 7]], [[0, 1], [3, 5], [2, 6], [4, 7]], [[0], [1, 3, 5], [2, 6], [4, 7]], [[0, 1, 3, 5], [2, 6], [4, 7]]] := by decide +kernel

def out110 : List Schedule := []

theorem checked110 : fastSearch 1 12 [3, 1, 0, 5, 2, 6, 4, 7] = out110 := by decide +kernel

def out111 : List Schedule := []

theorem checked111 : fastSearch 1 11 [0, 1, 5, 3, 4, 2, 7, 6] = out111 := by decide +kernel

def out112 : List Schedule := []

theorem checked112 : fastSearch 1 11 [5, 3, 1, 0, 4, 2, 7, 6] = out112 := by decide +kernel

def out113 : List Schedule := []

theorem checked113 : fastSearch 1 11 [0, 1, 5, 3, 2, 7, 4, 6] = out113 := by decide +kernel

def out114 : List Schedule := []

theorem checked114 : fastSearch 1 11 [5, 3, 1, 0, 2, 7, 4, 6] = out114 := by decide +kernel

def out115 : List Schedule := []

theorem checked115 : fastSearch 1 11 [0, 1, 3, 5, 7, 4, 2, 6] = out115 := by decide +kernel

def out116 : List Schedule := []

theorem checked116 : fastSearch 1 11 [1, 0, 3, 5, 7, 4, 2, 6] = out116 := by decide +kernel

def out117 : List Schedule := []

theorem checked117 : fastSearch 1 11 [0, 3, 1, 5, 7, 4, 2, 6] = out117 := by decide +kernel

def out118 : List Schedule := []

theorem checked118 : fastSearch 1 11 [3, 1, 0, 5, 7, 4, 2, 6] = out118 := by decide +kernel

def out119 : List Schedule := []

theorem checked119 : fastSearch 1 11 [0, 5, 3, 1, 7, 4, 2, 6] = out119 := by decide +kernel

end MarkedDeterminantCoverage1
