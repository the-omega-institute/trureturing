/- GID: D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction55
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.Data.List.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; premises=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark0/FastReduction55.checked1100
   digest: Kernel-checked exact fast sweep branches for mark 0. -/
import D5.S3.Geometry.LineAllEvenTenPoint.FastPartitions

open LineAllEven42059.Sweep

namespace MarkedDeterminantCoverage0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def out1100 : List Schedule := []

theorem checked1100 : fastSearch 0 8 [6, 4, 0, 7, 1, 3, 2, 5] = out1100 := by decide +kernel

def out1101 : List Schedule := []

theorem checked1101 : fastSearch 0 8 [0, 6, 4, 1, 7, 2, 5, 3] = out1101 := by decide +kernel

def out1102 : List Schedule := []

theorem checked1102 : fastSearch 0 8 [0, 4, 6, 7, 1, 2, 5, 3] = out1102 := by decide +kernel

def out1103 : List Schedule := []

theorem checked1103 : fastSearch 0 8 [6, 4, 0, 7, 1, 2, 5, 3] = out1103 := by decide +kernel

def out1104 : List Schedule := []

theorem checked1104 : fastSearch 0 8 [0, 4, 6, 1, 7, 5, 3, 2] = out1104 := by decide +kernel

def out1105 : List Schedule := []

theorem checked1105 : fastSearch 0 8 [4, 0, 6, 1, 7, 5, 3, 2] = out1105 := by decide +kernel

def out1106 : List Schedule := []

theorem checked1106 : fastSearch 0 8 [6, 4, 0, 1, 7, 5, 3, 2] = out1106 := by decide +kernel

def out1107 : List Schedule := []

theorem checked1107 : fastSearch 0 8 [0, 6, 4, 7, 1, 5, 3, 2] = out1107 := by decide +kernel

def out1108 : List Schedule := []

theorem checked1108 : fastSearch 0 8 [6, 4, 0, 7, 1, 5, 3, 2] = out1108 := by decide +kernel

theorem next1109 : fastNext 0 [0, 4, 6, 1, 7, 2, 3, 5] = [[[0], [4, 6], [1, 7], [2], [3], [5]], [[0], [4, 6], [1], [7], [2, 3], [5]], [[0], [4], [6], [1, 7], [2, 3], [5]], [[0, 4, 6], [1, 7], [2, 3], [5]], [[0], [4, 6], [1], [7], [2], [3, 5]], [[0], [4], [6], [1, 7], [2], [3, 5]], [[0, 4, 6], [1, 7], [2], [3, 5]], [[0], [4], [6], [1], [7], [2, 3, 5]], [[0, 4], [6], [1], [7], [2, 3, 5]], [[0, 4, 6], [1], [7], [2, 3, 5]], [[0], [4, 6], [1, 7], [2, 3, 5]], [[0, 4, 6], [1, 7], [2, 3, 5]]] := by decide +kernel

def out1110 : List Schedule := []

theorem checked1110 : fastSearch 0 9 [0, 4, 6, 1, 2, 7, 5, 3] = out1110 := by decide +kernel

def out1111 : List Schedule := []

theorem checked1111 : fastSearch 0 9 [0, 4, 1, 6, 7, 2, 5, 3] = out1111 := by decide +kernel

def out1112 : List Schedule := []

theorem checked1112 : fastSearch 0 9 [4, 0, 6, 1, 7, 2, 5, 3] = out1112 := by decide +kernel

theorem next1113 : fastNext 0 [0, 4, 1, 6, 2, 7, 3, 5] = [[[0], [4], [1, 6], [2, 7], [3], [5]], [[0], [4], [1, 6], [2], [7], [3, 5]], [[0], [4], [1], [6], [2, 7], [3, 5]], [[0, 4], [1, 6], [2, 7], [3, 5]]] := by decide +kernel

theorem next1114 : fastNext 0 [0, 4, 1, 2, 6, 3, 7, 5] = [[[0], [4], [1, 2, 6], [3], [7], [5]], [[0, 4], [1, 2, 6], [3], [7], [5]], [[0], [4], [1, 2], [6], [3, 7], [5]], [[0], [4], [1], [2, 6], [3, 7], [5]]] := by decide +kernel

def out1115 : List Schedule := []

theorem checked1115 : fastSearch 0 10 [0, 6, 4, 1, 2, 3, 7, 5] = out1115 := by decide +kernel

def out1116 : List Schedule := []

theorem checked1116 : fastSearch 0 10 [0, 1, 6, 4, 3, 2, 7, 5] = out1116 := by decide +kernel

def out1117 : List Schedule := []

theorem checked1117 : fastSearch 0 10 [6, 4, 1, 0, 3, 2, 7, 5] = out1117 := by decide +kernel

def out1118 : List Schedule := []

theorem checked1118 : fastSearch 0 10 [0, 1, 6, 4, 2, 7, 3, 5] = out1118 := by decide +kernel

def out1119 : List Schedule := []

theorem checked1119 : fastSearch 0 10 [6, 4, 1, 0, 2, 7, 3, 5] = out1119 := by decide +kernel

end MarkedDeterminantCoverage0
