/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction55
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark7/FastReduction55.checked1100
   digest: Kernel-checked exact fast sweep branches for mark 7. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage7

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1100 : List Schedule := []

theorem checked1100 : fastSearch 7 10 [0, 5, 3, 1, 4, 6, 2, 7] = out1100 := by decide +kernel

def out1101 : List Schedule := []

theorem checked1101 : fastSearch 7 10 [0, 3, 5, 4, 1, 6, 2, 7] = out1101 := by decide +kernel

def out1102 : List Schedule := []

theorem checked1102 : fastSearch 7 10 [5, 3, 0, 4, 1, 6, 2, 7] = out1102 := by decide +kernel

def out1103 : List Schedule := []

theorem checked1103 : fastSearch 7 10 [5, 3, 0, 1, 4, 2, 7, 6] = out1103 := by decide +kernel

def out1104 : List Schedule := []

theorem checked1104 : fastSearch 7 10 [5, 3, 0, 1, 4, 7, 6, 2] = out1104 := by decide +kernel

def out1105 : List Schedule := []

theorem checked1105 : fastSearch 7 10 [3, 0, 5, 4, 1, 7, 6, 2] = out1105 := by decide +kernel

def out1106 : List Schedule := []

theorem checked1106 : fastSearch 7 10 [0, 5, 3, 4, 1, 7, 6, 2] = out1106 := by decide +kernel

def out1107 : List Schedule := []

theorem checked1107 : fastSearch 7 10 [5, 3, 0, 4, 1, 7, 6, 2] = out1107 := by decide +kernel

theorem next1108 : fastNext 7 [0, 3, 5, 1, 4, 2, 6, 7] = [[[0, 3, 5], [1], [4], [2], [6], [7]], [[0, 3], [5], [1, 4], [2], [6], [7]], [[0], [3, 5], [1, 4], [2], [6], [7]], [[0, 3], [5], [1], [4], [2, 6], [7]], [[0], [3, 5], [1], [4], [2, 6], [7]], [[0], [3], [5], [1, 4], [2, 6], [7]], [[0, 3, 5], [1, 4], [2, 6], [7]], [[0, 3, 5], [1], [4], [2], [6, 7]], [[0, 3, 5], [1], [4], [2, 6, 7]], [[0, 3], [5], [1, 4], [2, 6, 7]], [[0], [3, 5], [1, 4], [2, 6, 7]], [[0, 3, 5], [1, 4], [2, 6, 7]]] := by decide +kernel

def out1109 : List Schedule := []

theorem checked1109 : fastSearch 7 10 [3, 5, 1, 0, 2, 6, 4, 7] = out1109 := by decide +kernel

def out1110 : List Schedule := []

theorem checked1110 : fastSearch 7 8 [5, 3, 6, 0, 1, 2, 4, 7] = out1110 := by decide +kernel

def out1111 : List Schedule := []

theorem checked1111 : fastSearch 7 8 [5, 3, 0, 6, 2, 1, 4, 7] = out1111 := by decide +kernel

def out1112 : List Schedule := []

theorem checked1112 : fastSearch 7 8 [3, 5, 6, 0, 2, 1, 4, 7] = out1112 := by decide +kernel

def out1113 : List Schedule := []

theorem checked1113 : fastSearch 7 8 [5, 3, 0, 6, 1, 4, 2, 7] = out1113 := by decide +kernel

def out1114 : List Schedule := []

theorem checked1114 : fastSearch 7 8 [3, 5, 6, 0, 1, 4, 2, 7] = out1114 := by decide +kernel

def out1115 : List Schedule := []

theorem checked1115 : fastSearch 7 8 [3, 5, 0, 6, 4, 2, 1, 7] = out1115 := by decide +kernel

def out1116 : List Schedule := []

theorem checked1116 : fastSearch 7 8 [5, 3, 6, 0, 4, 2, 1, 7] = out1116 := by decide +kernel

def out1117 : List Schedule := []

theorem checked1117 : fastSearch 7 8 [5, 3, 6, 0, 2, 1, 7, 4] = out1117 := by decide +kernel

def out1118 : List Schedule := []

theorem checked1118 : fastSearch 7 8 [5, 3, 6, 0, 1, 7, 4, 2] = out1118 := by decide +kernel

def out1119 : List Schedule := []

theorem checked1119 : fastSearch 7 8 [5, 3, 0, 6, 7, 4, 2, 1] = out1119 := by decide +kernel

end MarkedDeterminantCoverage7
